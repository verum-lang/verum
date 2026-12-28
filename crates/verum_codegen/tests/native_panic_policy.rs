//! T1536: explicit Panic uses the configured common runtime policy.
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[cfg(target_os = "macos")]
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;
use verum_codegen::llvm::context::FunctionContext;
use verum_codegen::llvm::instruction::lower_instruction;
use verum_codegen::llvm::vbc_lowering::{LoweringConfig, PanicStrategy, VbcToLlvmLowering};
use verum_llvm::attributes::{Attribute, AttributeLoc};
use verum_llvm::context::Context;
use verum_llvm::targets::{InitializationConfig, Target};
use verum_llvm::values::AnyValue;
use verum_vbc::instruction::{Instruction, Reg};
use verum_vbc::module::{FunctionDescriptor, VbcModule};

fn assert_try_begin_returns_twice(triple: &str, callee_name: &str, predeclare: bool) {
    let context = Context::create();
    let mut vbc = VbcModule::new("try_begin_contract".to_owned());
    let mut function = FunctionDescriptor::new(vbc.intern_string("main"));
    function.register_count = 2;
    function.return_type = verum_vbc::types::TypeRef::concrete(verum_vbc::types::TypeId::INT);
    function.instructions = Some(vec![
        Instruction::TryBegin { handler_offset: 4 },
        Instruction::LoadI {
            dst: Reg(0),
            value: 37,
        },
        Instruction::TryEnd,
        Instruction::Ret { value: Reg(0) },
        Instruction::GetException { dst: Reg(1) },
        Instruction::Ret { value: Reg(1) },
    ]);
    vbc.add_function(function);
    let config = LoweringConfig::new("try_begin_contract").with_target(triple);
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    let ordinary = lowering.module().add_function(
        "unmarked_internal",
        context.i32_type().fn_type(&[], false),
        None,
    );
    let entry = context.append_basic_block(ordinary, "entry");
    let builder = context.create_builder();
    builder.position_at_end(entry);
    builder.build_return(Some(&context.i32_type().const_int(47, false))).unwrap();
    if predeclare {
        lowering.module().add_function(
            callee_name,
            context
                .i32_type()
                .fn_type(&[context.ptr_type(Default::default()).into()], false),
            None,
        );
    }
    lowering.lower_module(&vbc).expect("lower real TryBegin");
    let module = lowering.module();
    let actual_calls = module.get_functions().any(|function| {
        function
            .print_to_string()
            .to_string()
            .contains(&format!("call i32 @{callee_name}("))
    });
    assert!(
        actual_calls,
        "TryBegin must call {callee_name} for {triple}"
    );
    let callee = module
        .get_function(callee_name)
        .expect("actual TryBegin callee");
    assert_eq!(
        callee.count_basic_blocks(),
        0,
        "{callee_name} must not become a zero-return stub"
    );
    assert_eq!(callee.get_linkage(), verum_llvm::module::Linkage::External);
    let kind = Attribute::get_named_enum_kind_id("returns_twice");
    assert!(
        callee
            .get_enum_attribute(AttributeLoc::Function, kind)
            .is_some(),
        "{triple}: actual callee lacks LLVM returns_twice: {}",
        callee.print_to_string(),
    );
    if callee_name == "_setjmp" {
        let longjmp = module.get_function("longjmp").expect("actual throw callee");
        assert_eq!(
            longjmp.count_basic_blocks(),
            0,
            "longjmp must remain linker-resolved"
        );
        assert_eq!(longjmp.get_linkage(), verum_llvm::module::Linkage::External);
        assert!(
            longjmp
                .get_enum_attribute(
                    AttributeLoc::Function,
                    Attribute::get_named_enum_kind_id("noreturn")
                )
                .is_some()
        );
    } else {
        assert!(module.get_function("_setjmp").is_none());
        assert!(module.get_function("longjmp").is_none());
    }
    let ordinary = module.get_function("unmarked_internal").expect("negative control");
    assert!(ordinary.get_enum_attribute(AttributeLoc::Function, kind).is_none());
    assert!(ordinary.print_to_string().to_string().contains("ret i32 47"));
}

#[test]
fn darwin_try_begin_marks_the_actual_setjmp_callee_returns_twice() {
    for triple in ["aarch64-apple-darwin", "x86_64-apple-darwin"] {
        assert_try_begin_returns_twice(triple, "_setjmp", false);
        assert_try_begin_returns_twice(triple, "_setjmp", true);
    }
}

#[test]
fn sjlj_try_begin_preserves_the_same_double_return_contract() {
    for triple in ["aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu"] {
        assert_try_begin_returns_twice(triple, "llvm.eh.sjlj.setjmp", false);
    }
}

#[test]
fn explicit_panic_calls_canonical_runtime_abi() {
    let context = Context::create();
    let module = context.create_module("panic_policy");
    let function = module.add_function("probe", context.void_type().fn_type(&[], false), None);
    let mut vbc = VbcModule::new("panic_policy".to_owned());
    let message_id = vbc.intern_string("exact panic message");
    let mut ctx = FunctionContext::with_vbc_module(&context, &module, &vbc, function, "probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    lower_instruction(
        &mut ctx,
        &Instruction::Panic {
            message_id: message_id.0,
        },
    )
    .expect("lower panic");
    module.verify().expect("valid IR");
    let ir = function.print_to_string().to_string();
    assert!(ir.contains("call void @verum_panic(ptr"), "{ir}");
    assert!(ir.contains("i64 19, ptr null, i32 0"), "{ir}");
    assert!(!ir.contains("exit") && !ir.contains("puts"), "{ir}");
}

#[test]
fn explicit_panic_retains_the_complete_counted_source_literal() {
    let ast = verum_fast_parser::Parser::new(r#"fn probe() { panic("é\0tail\0雪"); }"#)
        .parse_module()
        .unwrap();
    let vbc = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let id = vbc.find_function_by_name("probe").unwrap();
    let body = vbc.get_function(id).unwrap();
    let start = body.bytecode_offset as usize;
    let code = &vbc.bytecode[start..start + body.bytecode_length as usize];
    let ops = verum_vbc::bytecode::decode_instructions(code).unwrap();
    let panic = ops
        .iter()
        .find(|op| matches!(op, Instruction::Panic { .. }))
        .unwrap();
    let context = Context::create();
    let module = context.create_module("counted_panic");
    let function = module.add_function("probe", context.void_type().fn_type(&[], false), None);
    let mut ctx = FunctionContext::with_vbc_module(&context, &module, &vbc, function, "probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    lower_instruction(&mut ctx, panic).unwrap();
    module.verify().unwrap();
    let data = module.get_global("panic_msg").unwrap();
    let bytes = data.get_initializer().unwrap().into_array_value();
    assert_eq!(bytes.as_const_string(), Some("é\0tail\0雪\0".as_bytes()));
    let ir = function.print_to_string().to_string();
    assert!(
        ir.contains("@verum_panic(ptr @panic_msg, i64 11, ptr null, i32 0)"),
        "{ir}"
    );
}

#[test]
fn assertion_failure_uses_counted_stderr_and_keeps_exit_one() {
    use verum_llvm::targets::TargetTriple;

    for target in [
        "aarch64-apple-darwin",
        "x86_64-apple-darwin",
        "aarch64-unknown-linux-gnu",
        "x86_64-unknown-linux-gnu",
        "aarch64-pc-windows-msvc",
        "x86_64-pc-windows-msvc",
    ] {
        let context = Context::create();
        let module = context.create_module("assert_output");
        module.set_triple(&TargetTriple::create(target));
        let ty = context
            .void_type()
            .fn_type(&[context.i64_type().into()], false);
        let function = module.add_function("probe", ty, None);
        let mut vbc = VbcModule::new("assert_output".into());
        let message_id = vbc.intern_string("é\0tail").0;
        let mut ctx = FunctionContext::with_vbc_module(&context, &module, &vbc, function, "probe");
        ctx.builder()
            .position_at_end(context.append_basic_block(function, "entry"));
        ctx.set_register(0, function.get_first_param().unwrap());
        lower_instruction(
            &mut ctx,
            &Instruction::Assert {
                cond: Reg(0),
                message_id,
            },
        )
        .unwrap();
        ctx.builder().build_return(None).unwrap();
        module.verify().unwrap();

        let body = function.print_to_string().to_string();
        let len = "Assertion failed: é\0tail\n".len();
        assert!(
            body.lines()
                .any(|line| line.contains("@verum_internal_write_all(i64 2,")
                    && line.contains(&format!("i64 {len})"))),
            "{target}: {body}"
        );
        assert!(
            body.contains("@verum_internal_exit_i64(i64 1)"),
            "{target}: {body}"
        );
        assert!(!body.contains("@verum_internal_puts"), "{target}: {body}");
    }
}

#[cfg(target_os = "macos")]
#[test]
fn assertion_diagnostics_leave_program_output_intact_under_both_policies() {
    let source = r#"
        fn main() -> Int {
            assert(true, "must stay silent");
            print(73);
            assert(false, "é\0tail");
            0
        }
    "#;
    for policy in [PanicStrategy::Unwind, PanicStrategy::Abort] {
        let result = native_process(source, policy, false);
        assert_eq!(result.status.code(), Some(1), "{policy:?}: {result:?}");
        assert_eq!(result.stdout.as_slice(), b"73\n", "{policy:?}: {result:?}");
        assert_eq!(
            result.stderr.as_slice(),
            "Assertion failed: é\0tail\n".as_bytes(),
            "{policy:?}: {result:?}"
        );
    }
}

#[test]
fn raw_and_decoded_exception_dispositions_use_the_same_native_operations() {
    use verum_vbc::instruction::ExtendedSubOpcode as Ext;

    for (op, operands, canonical, routine) in [
        (
            Ext::DiscardException,
            vec![1],
            Instruction::DiscardException { dst: Reg(1) },
            "verum_exception_discard",
        ),
        (
            Ext::RethrowException,
            vec![],
            Instruction::RethrowException,
            "verum_exception_rethrow",
        ),
    ] {
        for instr in [
            canonical,
            Instruction::Extended {
                sub_op: op.to_byte(),
                operands: operands.clone(),
            },
        ] {
            let context = Context::create();
            let module = context.create_module("exception_disposition");
            let function =
                module.add_function("probe", context.void_type().fn_type(&[], false), None);
            let vbc = VbcModule::new("exception_disposition".into());
            let mut ctx =
                FunctionContext::with_vbc_module(&context, &module, &vbc, function, "probe");
            let entry = context.append_basic_block(function, "entry");
            ctx.builder().position_at_end(entry);
            lower_instruction(&mut ctx, &instr).unwrap();
            if op == Ext::DiscardException {
                lower_instruction(&mut ctx, &Instruction::LoadUnit { dst: Reg(2) }).unwrap();
                assert_eq!(
                    ctx.get_register(1).unwrap().get_type(),
                    ctx.get_register(2).unwrap().get_type(),
                );
                ctx.builder().build_return(None).unwrap();
            }
            module.verify().unwrap();
            let ir = function.print_to_string().to_string();
            assert!(ir.contains(&format!("call void @{routine}()")), "{ir}");
            assert_eq!(
                ir.contains("unreachable"),
                op == Ext::RethrowException,
                "{ir}"
            );
        }
    }
    let context = Context::create();
    let module = context.create_module("malformed_disposition");
    let function = module.add_function("probe", context.void_type().fn_type(&[], false), None);
    let vbc = VbcModule::new("malformed_disposition".into());
    let mut ctx = FunctionContext::with_vbc_module(&context, &module, &vbc, function, "probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    for (op, operands) in [
        (Ext::DiscardException, vec![0x80]),
        (Ext::RethrowException, vec![1]),
    ] {
        assert!(
            lower_instruction(
                &mut ctx,
                &Instruction::Extended {
                    sub_op: op.to_byte(),
                    operands
                }
            )
            .is_err()
        );
    }
}

#[test]
fn runtime_unwind_throws_an_owned_message_packet_while_abort_terminates() {
    Target::initialize_native(&InitializationConfig::default()).expect("native target");
    for policy in [PanicStrategy::Unwind, PanicStrategy::Abort] {
        let context = Context::create();
        let mut config = LoweringConfig::new("runtime_panic_policy");
        config.panic_strategy = policy;
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&VbcModule::new("runtime_panic_policy".to_owned()))
            .expect("ordinary runtime setup");
        let module = lowering.module();
        let panic = module.get_function("verum_panic").expect("canonical panic");
        assert_eq!(panic.count_params(), 4);
        let ir = panic.print_to_string().to_string();
        match policy {
            PanicStrategy::Unwind => {
                assert!(ir.contains("@verum_text_from_stride"), "{ir}");
                assert!(
                    ir.contains("@verum_exception_raise(i64 %panic_packet, i8 2)"),
                    "{ir}"
                );
                assert!(!ir.contains("@_exit(") && !ir.contains("@verum_os_exit("), "{ir}");
                assert!(!ir.contains("@verum_exception_throw(i64 0)"), "{ir}");
                let discard = module.get_function("verum_exception_discard").unwrap().print_to_string().to_string();
                assert!(discard.contains("@verum_text_free") && discard.contains("@verum_dealloc"), "{discard}");
                let rethrow = module.get_function("verum_exception_rethrow").unwrap().print_to_string().to_string();
                assert!(rethrow.contains("@verum_exception_raise(i64 %value, i8 %origin)"), "{rethrow}");
            }
            PanicStrategy::Abort => {
                assert!(
                    ir.contains("@_exit(i32 1)") || ir.contains("@verum_os_exit(i32 1)"),
                    "{ir}"
                );
                assert!(!ir.contains("@verum_exception_throw"), "{ir}");
                assert!(!ir.contains("@verum_exception_raise"), "{ir}");
            }
        }
    }
}

#[cfg(target_os = "macos")]
fn native_process(
    source: &str,
    strategy: PanicStrategy,
    trace_releases: bool,
) -> std::process::Output {
    // catch_unwind constructs both carriers. Native cleanup needs their real
    // descriptors even when the caller immediately throws or exits.
    let module = stdlib_client::module("base/maybe.vr Maybe\nbase/result.vr Result", source);
    native_image(module, strategy, trace_releases)
}

#[cfg(target_os = "macos")]
fn native_image(module: verum_vbc::VbcModule, strategy: PanicStrategy, trace_releases: bool) -> std::process::Output {
    use std::process::Command;
    use verum_llvm::OptimizationLevel;
    use verum_llvm::targets::{CodeModel, FileType, RelocMode, TargetMachine};
    use verum_vbc::{deserialize::deserialize_module_validated, serialize::serialize_module};

    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    let wire = source_image::specialize(wire);
    let context = Context::create();
    let mut config = LoweringConfig::debug("panic_value").with_debug_info(false);
    config.panic_strategy = strategy;
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    lowering.lower_module(&wire).expect("native lowering");
    let module = lowering.module();
    if trace_releases {
        // Instrument the actual return after both native deallocators. The same
        // source runs separately without instrumentation.
        let cleanup = module.get_function("verum_exception_discard").unwrap();
        let release = cleanup
            .get_basic_blocks()
            .into_iter()
            .find(|block| block.get_name().to_bytes() == b"release_packet")
            .unwrap();
        let builder = context.create_builder();
        builder.position_before(&release.get_terminator().unwrap());
        let marker = "retired panic packet\n";
        let bytes = builder
            .build_global_string_ptr(marker, "release_marker")
            .unwrap();
        let int = context.i64_type();
        builder
            .build_call(
                module.get_function("write").unwrap(),
                &[
                    int.const_int(2, false).into(),
                    bytes.as_pointer_value().into(),
                    int.const_int(marker.len() as u64, false).into(),
                ],
                "",
            )
            .unwrap();
    }
    let triple = TargetMachine::get_default_triple();
    let machine = Target::from_triple(&triple)
        .unwrap()
        .create_target_machine(
            &triple,
            "generic",
            "",
            OptimizationLevel::None,
            RelocMode::PIC,
            CodeModel::Default,
        )
        .unwrap();
    module.set_data_layout(&machine.get_target_data().get_data_layout());
    module.verify().expect("verified native IR");
    let temp = tempfile::tempdir().unwrap();
    let object = temp.path().join("panic.o");
    let binary = temp.path().join("panic");
    machine
        .write_to_file(module, FileType::Object, &object)
        .unwrap();
    let linked = Command::new("cc")
        .arg(&object)
        .args(["-Wl,-dead_strip", "-nostdlib", "-lSystem", "-o"])
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        linked.status.success(),
        "{}",
        String::from_utf8_lossy(&linked.stderr)
    );
    Command::new(binary).output().unwrap()
}

#[cfg(target_os = "macos")]
#[test]
fn caught_and_uncaught_runtime_messages_reach_the_native_process() {
    for caught in [true, false] {
        let body = if caught {
            r#"if check("first") == 1 && check("второе сообщение") == 1 { 86 } else { 42 }"#
        } else {
            r#"fail("uncaught второй"); 0"#
        };
        let source = format!(r#"
            module core.intrinsics.control;
            type Location is {{ line: Int }};
            type IntrinsicPanicInfo is {{ message: Text, location: Maybe<Location> }};
            @intrinsic("catch_unwind")
            fn fence<T>(f:fn()->T)->Result<T,IntrinsicPanicInfo> {{ @intrinsic("catch_unwind", f) }}
            fn fail(message:Text)->Never {{ @intrinsic("panic", message) }}
            fn check(message:Text)->Int {{
                let result = fence(|| {{ fail(message); 0 }});
                match result {{ Result.Err(info) => if info.message == message {{ 1 }} else {{ 2 }}, _ => 3 }}
            }}
            fn main()->Int {{ {body} }}
        "#);
        let actual = native_process(&source, if caught { PanicStrategy::Unwind } else { PanicStrategy::Abort }, false);
        if caught {
            assert_eq!(actual.status.code(), Some(86), "{}", String::from_utf8_lossy(&actual.stderr));
        } else {
            assert_eq!(actual.status.code(), Some(1));
            assert!(String::from_utf8_lossy(&actual.stderr).contains("uncaught второй"));
        }
    }
}

#[cfg(target_os = "macos")]
#[test]
fn native_process_discards_and_forwards_with_the_original_issuer() {
    let source = r#"
        fn main()->Int {
            let ignored = try { panic("discard this owned panic"); 0 } recover |unused| { 20 };
            let propagated = try {
                try { panic("forward this owned panic"); 0 } recover |inner| { throw inner }
            } recover |_| { 36 };
            let raw = try { try { throw 17 } recover |inner| { throw inner } }
                recover |value| { value };
            ignored + propagated + raw
        }
    "#;
    for trace in [false, true] {
        let output = native_process(source, PanicStrategy::Unwind, trace);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(73), "{stderr}");
        assert!(
            stderr.contains("discard this owned panic")
                && stderr.contains("forward this owned panic"),
            "{stderr}"
        );
        assert_eq!(
            stderr.matches("retired panic packet\n").count(),
            if trace { 2 } else { 0 },
            "{stderr}"
        );
    }
}

#[cfg(target_os = "macos")]
#[test]
fn regular_panic_homonyms_return_under_both_panic_policies() {
    let source = include_str!("../../verum_vbc/tests/fixtures/panic_homonyms.vr");
    for policy in [PanicStrategy::Unwind, PanicStrategy::Abort] {
        let child = native_process(source, policy, false);
        assert_eq!(child.status.code(), Some(73), "{}", String::from_utf8_lossy(&child.stderr));
    }
}

#[cfg(target_os = "macos")]
#[test]
fn native_located_panic_preserves_fields_and_keeps_exit_fatal() {
    let source = include_str!("../../verum_vbc/tests/fixtures/located_panic.vr");
    for (entry, policy, expected) in [
        ("main", PanicStrategy::Unwind, 73),
        ("pass_throw", PanicStrategy::Unwind, 39),
        ("fatal", PanicStrategy::Unwind, 37),
        ("main", PanicStrategy::Abort, 101),
    ] {
        let selected = source.replace("fn main()", "fn located()");
        let entry = if entry == "main" { "located" } else { entry };
        let selected = format!("{selected}\nfn main()->Int {{ {entry}() }}");
        let result = native_process(&selected, policy, false);
        assert_eq!(result.status.code(), Some(expected), "{entry}: {}", String::from_utf8_lossy(&result.stderr));
    }
}

#[cfg(target_os = "macos")]
#[path = "../../verum_vbc/tests/fixtures/public_panic.rs"]
mod public_panic;

#[cfg(target_os = "macos")]
#[test]
fn async_callbacks_keep_their_own_results_and_panic_locations_across_tasks() {
    let module = public_panic::program(include_str!(
        "../../verum_vbc/tests/fixtures/async_panic_boundary.vr"
    ));
    let output = native_image(module, PanicStrategy::Unwind, false);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(73), "{stderr}");
}

#[cfg(target_os = "macos")]
#[test]
fn public_panic_handler_notifies_once_and_fatal_entry_terminates() {
    let source = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../verum_vbc/tests/fixtures/public_panic.vr"),
    ).unwrap();
    let renamed = source.replace("fn main()", "fn recover_entry()");
    let mut failures = verum_common::List::new();
    for (entry, policy, expected) in [
        ("recover_entry", PanicStrategy::Unwind, 73),
        ("recover_entry", PanicStrategy::Abort, 101),
        ("fatal_entry", PanicStrategy::Unwind, 134),
        ("default_entry", PanicStrategy::Unwind, 74),
        ("no_site_entry", PanicStrategy::Unwind, 75),
        ("cleared_entry", PanicStrategy::Unwind, 76),
        ("captured_entry", PanicStrategy::Unwind, 77),
    ] {
        let module = public_panic::program(&format!("{renamed}\nfn main()->Int {{ {entry}() }}"));
        let out = native_image(module, policy, false);
        let stderr = String::from_utf8_lossy(&out.stderr);
        if out.status.code() != Some(expected) {
            failures.push(format!("{entry} returned {:?}, expected {expected}: {stderr}", out.status.code()));
        } else if matches!(entry, "default_entry" | "cleared_entry" | "captured_entry") {
            assert_eq!(stderr, "panic: обычная паника at файл проверки.vr:47:5\n");
        }
        if entry == "no_site_entry" { assert_eq!(stderr, "panic: без позиции\n"); }
    }
    assert!(failures.is_empty(), "{failures:?}");
}

#[test]
fn t2710_verum_defer_push_bounds_checks_fixed_defer_stack_capacity() {
    Target::initialize_native(&InitializationConfig::default()).expect("native target");
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(&context, LoweringConfig::new("defer_bounds"));
    lowering
        .lower_module(&VbcModule::new("defer_bounds".to_owned()))
        .expect("lower runtime defer helpers");
    let module = lowering.module();
    let defer_push = module
        .get_function("verum_defer_push")
        .expect("verum_defer_push must be emitted");
    assert!(defer_push.verify(true), "verum_defer_push IR must verify");
    let ir = defer_push.print_to_string().to_string();
    assert!(
        ir.contains("icmp ult i64 %cnt, 1024"),
        "verum_defer_push must unsigned-bounds-check cnt < 1024 before indexing defers[]:\n{ir}"
    );
    assert!(
        ir.contains("call void @verum_panic(") && ir.contains("unreachable"),
        "verum_defer_push overflow branch must trap via verum_panic + unreachable:\n{ir}"
    );
}
