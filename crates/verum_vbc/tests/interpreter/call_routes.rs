//! Classify direct Calls without touching host services or argument registers.
use super::Route;
use crate::{
    bytecode::encode_instruction,
    instruction::Instruction,
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    types::{TypeId, TypeRef},
};

fn check(name: &str, argc: u8, expected: Route) {
    // Interception examines the actual Call. A descriptor with a different
    // arity cannot authorize caching the verdict for its other callers.
    for params in [argc, argc ^ 1] {
        let mut module = VbcModule::new("routes".into());
        let id = FunctionId(0);
        let mut f = FunctionDescriptor::new(module.intern_string(name));
        f.id = id;
        f.register_count = 4;
        f.return_type = TypeRef::Concrete(TypeId::UNIT);
        for _ in 0..params {
            f.params.push(ParamDescriptor {
                name: module.intern_string("x"),
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            });
        }
        f.bytecode_length = encode_instruction(&Instruction::RetV, &mut module.bytecode) as u32;
        module.add_function(f);
        module.header.function_table_count = 1;
        let descriptor = module.get_function(id).unwrap();
        assert_eq!(
            Route::select(&module, descriptor, argc),
            expected,
            "{name}, argc={argc}, params={params}"
        );
    }
}

fn runtime(name: &str, argc: u8) {
    check(name, argc, Route::Runtime);
    check(name, argc ^ 1, Route::Body);
}

#[test]
fn direct_char_and_text_selectors_respect_the_owner_boundary() {
    runtime("Char.make_ascii_lowercase", 1);
    runtime("foreign.Char.make_ascii_uppercase", 1);
    runtime("Text.new", 0);
    runtime("foreign.Text.new", 0);
    check("Heap.into_inner", 1, Route::Wrapper);
    check("Heap.new", 1, Route::Body);
    check("foreign.identity", 1, Route::Body);
    check("foreign.NotChar.make_ascii_uppercase", 1, Route::Body);
    check("foreign.Char.to_ascii_uppercase", 1, Route::Body);
    check("foreign.NotText.new", 0, Route::Body);
    check("foreign.Text.newer", 0, Route::Body);
}

#[test]
fn env_distinguishes_qualified_operations_and_unqualified_bridges() {
    for (name, argc) in [
        ("core.base.env.var", 1),
        ("core.base::env.set_var", 2),
        ("foreign.var_opt", 1),
        ("remove_var", 1),
        ("current_dir", 0),
        ("foreign.set_current_dir", 1),
        ("get_env_impl", 1),
        ("set_env_impl", 2),
        ("unset_env_impl", 1),
    ] {
        runtime(name, argc);
    }
    check("var", 1, Route::Body);
    check("foreign.env.set_var", 2, Route::Body);
    check("foreign.current_directory", 0, Route::Body);
}

#[test]
fn stdio_uses_the_leaf_and_exact_argument_count() {
    for name in [
        "print",
        "core.io.stdio.println",
        "foreign.eprint",
        "eprintln",
    ] {
        runtime(name, 1);
    }
    runtime("foreign.println_empty", 0);
    check("foreign.sprint", 1, Route::Body);
}

#[test]
fn network_calls_distinguish_listener_udp_and_unqualified_names() {
    for name in [
        "core.net.tcp.connect",
        "core.net::tcp.connect",
        "foreign.TcpStream.connect",
        "foreign.TcpListener.bind",
        "foreign.UdpSocket.bind",
        "core.net.udp.bind",
    ] {
        runtime(name, 1);
    }
    // The current direct runtime admits net::udp as a network qualifier.
    // Only the dotted form or UdpSocket selects the UDP operation.
    check("core.net::udp.connect", 1, Route::Runtime);
    check("core.net::udp.bind", 1, Route::Body);
    check("core.net.udp.connect", 1, Route::Body);
    check("foreign.UdpSocket.connect", 1, Route::Body);
    check("foreign.TcpStream.bind", 1, Route::Body);
    check("foreign.connect", 1, Route::Body);
    check("foreign.bind", 1, Route::Body);
}

#[test]
fn process_polling_requires_the_exact_module_while_fd_bridges_use_the_leaf() {
    for (name, argc) in [
        ("core.io.process.try_wait_for_child", 1),
        ("core.io.process.prepare_async_stdin_fd", 1),
        ("core.io.process.read_ready_chunk", 2),
        ("core.io.process.write_ready_chunk", 2),
        ("foreign.spawn_child", 1),
        ("wait_for_child", 1),
        ("native_fd_write_all", 2),
        ("foreign.__fd_read_chunk_raw", 2),
        ("__fd_close_raw_buf", 1),
        ("native_kill", 2),
    ] {
        runtime(name, argc);
    }
    check("try_wait_for_child", 1, Route::Body);
    check("foreign.core.io.process.read_ready_chunk", 2, Route::Body);
    check("core.io.process.next.write_ready_chunk", 2, Route::Body);
    check("foreign.write_all_to_fd", 2, Route::Body);
    #[cfg(windows)]
    runtime("core.io.process.write_all_to_fd", 2);
    #[cfg(not(windows))]
    check("core.io.process.write_all_to_fd", 2, Route::Body);
}
