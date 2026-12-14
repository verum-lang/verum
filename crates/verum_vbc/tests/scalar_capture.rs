//! Shared scalar captures keep one payload across callable copies and destruction.
#![cfg(feature = "codegen")]
#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

use verum_vbc::{
    Instruction, VbcModule, bytecode, deserialize::deserialize_module_validated,
    interpreter::Interpreter, serialize::serialize_module,
};

const SOME: &str = r#"
    fn capture() -> Int {
        let mut seen = false;
        let result = Maybe.Some(42).inspect(|value| { seen = *value == 42; });
        assert(seen);
        assert_eq(result.unwrap(), 42);
        73
    }
"#;

fn compile(source: &str) -> VbcModule {
    joined_task::module_from_units(
        "base/maybe.vr Maybe Maybe<T>.unwrap Maybe<T>.inspect Maybe<T>.is_none",
        "base/maybe.vr",
        source,
        &[],
    )
}

fn check(source: &str, error: Option<&str>) {
    let direct = compile(source);
    let wire = deserialize_module_validated(&serialize_module(&direct).unwrap()).unwrap();
    for module in [direct, wire] {
        let id = module
            .find_function_by_name("core.base.maybe.capture")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let base = vm.state.heap.allocated();
        for _ in 0..3 {
            let result = vm.execute_function(id);
            if let Some(marker) = error {
                let message = result.unwrap_err().to_string();
                assert!(message.contains(marker), "{message}");
            } else {
                assert_eq!(result.unwrap().try_as_i64(), Some(73));
            }
            assert_eq!(
                vm.state.heap.allocated(),
                base,
                "every owner must be released"
            );
        }
    }
}

#[test]
fn inspect_takes_and_skips_a_shared_bool() {
    check(SOME, None);
    check(
        r#"
        fn capture() -> Int {
            let mut seen = false;
            let opt: Maybe<Int> = Maybe.None;
            let result = opt.inspect(|_| { seen = true; });
            assert(!seen);
            assert(result.is_none());
            73
        }
    "#,
        None,
    );
}

#[test]
fn outer_and_siblings_observe_each_other() {
    check(
        r#"
        fn capture() -> Int {
            let mut amount = 2;
            let bump = || { amount += 1; };
            let read = || amount;
            bump();
            assert_eq(read(),3);
            amount = 71;
            bump();
            bump();
            assert_eq(amount,73);
            read()
        }
    "#,
        None,
    );
}

#[test]
fn copies_outlive_the_defining_frame() {
    check(
        r#"
        fn make() -> fn() -> Int {
            let mut total = 71;
            || { total += 1; total }
        }
        fn capture() -> Int {
            let first = make();
            let next = first;
            assert_eq(first(),72);
            next()
        }
    "#,
        None,
    );
}

#[test]
fn early_exit_skips_creation_of_the_outer_callback() {
    check(
        r#"
        fn choose(skip: Bool) -> Int {
            let mut seen = false;
            if skip { return 73; }
            let update = || { seen = true; };
            update();
            if seen { 73 } else { 0 }
        }
        fn capture() -> Int {
            assert_eq(choose(true),73);
            choose(false)
        }
    "#,
        None,
    );
}

#[test]
fn unwind_preserves_callback_error_and_releases_owners() {
    check(
        r#"
        fn capture() -> Int {
            let mut seen = false;
            let result = Maybe.Some(42).inspect(|value| {
                seen = true;
                assert(*value != 42, "inside callback");
            });
            assert(seen);
            result.unwrap()
        }
    "#,
        Some("inside callback"),
    );
}

fn remove_owner(index: usize) -> VbcModule {
    let mut module = compile(SOME);
    let original = std::mem::take(&mut module.bytecode);
    let mut formed = 0;
    for function in &mut module.functions {
        let start = function.bytecode_offset as usize;
        let mut body = bytecode::decode_instructions(
            &original[start..start + function.bytecode_length as usize],
        )
        .unwrap();
        bytecode::jump_offsets_to_instr_indices(&mut body);
        for instruction in &mut body {
            if let Instruction::NewClosure {
                captures,
                owns_captures,
                ..
            } = instruction
                && !captures.is_empty()
            {
                assert!(*owns_captures);
                if formed == index {
                    *owns_captures = false;
                }
                formed += 1;
            }
        }
        bytecode::fixup_jump_offsets(&mut body);
        function.bytecode_offset = module.bytecode.len() as u32;
        for instruction in body {
            bytecode::encode_instruction(&instruction, &mut module.bytecode);
        }
        function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
        function.instructions = None;
    }
    assert_eq!(formed, 2);
    module
}

#[test]
fn both_environments_require_owned_producers() {
    for index in 0..2 {
        let direct = remove_owner(index);
        let wire = deserialize_module_validated(&serialize_module(&direct).unwrap()).unwrap();
        for module in [direct, wire] {
            let id = module
                .find_function_by_name("core.base.maybe.capture")
                .unwrap();
            let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
            let error = vm.execute_function(id).unwrap_err();
            assert!(
                error.to_string().contains("requires an owned lifecycle"),
                "{error:?}"
            );
        }
    }
}

#[test]
fn nested_captures_and_shadowing_keep_distinct_owners() {
    check(
        r#"
        fn capture() -> Int {
            let mut value = 71;
            let outer = || {
                let inner = || { value += 1; };
                inner();
            };
            {
                let mut value = 3;
                let update = || { value += 1; };
                update();
                assert_eq(value,4);
            }
            outer();
            outer();
            value
        }
    "#,
        None,
    );
}

#[test]
fn independent_cells_and_skipped_branch() {
    check(
        r#"
        fn choose(skip: Bool) -> Int {
            let mut value = 71;
            let mut seen = false;
            if !skip {
                let update = || { value += 2; seen = true; };
                update();
            }
            assert(seen != skip);
            value
        }
        fn capture() -> Int {
            assert_eq(choose(true),71);
            choose(false)
        }
    "#,
        None,
    );
}
