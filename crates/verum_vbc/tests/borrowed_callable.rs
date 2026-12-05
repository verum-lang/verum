//! A loan of a callable reads its current formation without taking ownership.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
#[path = "support/stdlib_client.rs"]
mod stdlib_client;
use verum_vbc::{
    Instruction, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

const SOURCE: &str = r#"
module borrowed_callable;
type Callbacks is { first: fn(&Int) -> Int, second: fn(&Int) -> Int };
fn add_four(n: &Int) -> Int { *n + 4 }
fn compose(maps: &Callbacks, x: &Int) -> Int {
    let first = &maps.first;
    let second = &maps.second;
    let mid = first(x);
    second(&mid)
}
fn apply(action: &fn(&Int) -> Int, x: &Int) -> Int { action(x) }
fn probe() -> Int {
    let factor = 3;
    let callbacks = Callbacks { first: add_four, second: |n: &Int| *n * factor };
    let x = 5;
    let result = compose(&callbacks, &x);
    let same = apply(&callbacks.second, &result);
    if result == 27 && same == 81 && compose(&callbacks, &x) == 27 { 1 } else { 0 }
}
"#;

fn check(image: VbcModule) {
    for (name, calls) in [("compose", 2), ("apply", 1)] {
        let id = image
            .find_function_by_name(&format!("borrowed_callable.{name}"))
            .unwrap();
        let body = &image.functions[id.0 as usize];
        let start = body.bytecode_offset as usize;
        let end = start + body.bytecode_length as usize;
        let operations = decode_instructions(&image.bytecode[start..end]).unwrap();
        assert_eq!(
            operations
                .iter()
                .filter(|op| matches!(op, Instruction::CallClosureTyped { .. }))
                .count(),
            calls
        );
    }
    let entry = image
        .find_function_by_name("borrowed_callable.probe")
        .unwrap();
    let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
    let result = vm.execute_function(entry).unwrap();
    assert_eq!(result.try_as_i64(), Some(1));
}

#[test]
fn borrowed_function_and_captured_closure_keep_their_callable_signature() {
    let ast = Parser::new(SOURCE).parse_module().unwrap();
    for gathered in [false, true] {
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("borrowed_callable"));
        let image = if gathered {
            let units = [("borrowed_callable", &ast)];
            compiler.initialize();
            compiler.collect_owned_unit_declarations(&units).unwrap();
            compiler
                .compile_owned_unit_items(&units, ItemFailurePolicy::Strict)
                .unwrap();
            compiler.finalize_module().unwrap()
        } else {
            compiler.compile_module(&ast).unwrap()
        };
        let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
        check(image);
        check(wire);
    }
}

#[test]
fn borrowed_callback_initializes_the_declared_generic_slot() {
    let image = stdlib_client::module(
        include_str!("fixtures/heap_callable_slot.symbols"),
        r#"
            module callback_slot;
            mount core.mem.allocator.{cbgr_alloc, cbgr_dealloc};
            fn fill<T>(out: &unsafe mut T, callback: &fn() -> T) {
                unsafe { @intrinsic("heap_slot_init", out, (*callback)()); }
            }
            fn fill_implicit<T>(out: &unsafe mut T, callback: &fn() -> T) {
                unsafe { @intrinsic("heap_slot_init", out, callback()); }
            }
            fn read_number() -> Int { 36 }
            fn probe() -> Int {
                let raw = match cbgr_alloc(8, 8) {
                    Result.Ok((address, _, _)) => address, Result.Err(_) => return 1,
                };
                let slot = raw as &unsafe mut Int;
                fill(slot, &read_number);
                let first: Int = unsafe { @intrinsic("heap_slot_take", slot) };
                let extra = 1;
                let increment: fn() -> Int = || first + extra;
                fill_implicit(slot, &increment);
                let second: Int = unsafe { @intrinsic("heap_slot_take", slot) };
                let _ = unsafe { cbgr_dealloc(raw as &unsafe Byte) };
                first + second
            }
        "#,
    );
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for module in [image, wire] {
        let probe = module.find_function_by_name("callback_slot.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn a_borrowed_call_cannot_initialize_an_unrelated_slot() {
    for (name, callback, call) in [
        ("wrong_result", "&fn() -> Bool", "(*callback)()"),
        ("wrong_arity", "&fn(Int) -> Int", "callback()"),
        ("not_callable", "&Int", "(*callback)()"),
    ] {
        let source = format!(r#"
            module {name};
            fn initialize(out: &unsafe mut Int, callback: {callback}) {{
                unsafe {{ @intrinsic("heap_slot_init", out, {call}); }}
            }}
        "#);
        let module = Parser::new(&source).parse_module().unwrap();
        let units = [(name, &module)];
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new(name));
        compiler.initialize();
        compiler.collect_owned_unit_declarations(&units).unwrap();
        assert!(compiler.compile_owned_unit_items(&units, ItemFailurePolicy::Strict).is_err(), "{name}");
    }
}
