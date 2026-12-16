//! Mutable scalar captures preserve payload identity and release their owners (T2867, T5374).
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, TypeId, TypeRef, VbcModule, bytecode, codegen::VbcCodegen,
    deserialize::deserialize_module_validated, interpreter::Interpreter,
    serialize::serialize_module,
};

fn modules(source: &str) -> [VbcModule; 2] {
    let ast = Parser::new(source).parse_module().unwrap();
    let direct = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&direct).unwrap()).unwrap();
    [direct, wire]
}

fn exercise(source: &str, expected_error: Option<&str>) {
    for module in modules(source) {
        let entry = module.find_function_by_name("probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let before = vm.state.heap.allocated();
        for _ in 0..3 {
            let result = vm.execute_function(entry);
            if let Some(marker) = expected_error {
                let err = result.unwrap_err().to_string();
                assert!(err.contains(marker), "{err}");
            } else {
                assert_eq!(result.unwrap().try_as_i64(), Some(73));
            }
            assert_eq!(vm.state.heap.allocated(), before);
        }
    }
}

#[test]
fn shared_numeric_updates_retain_width_and_release_both_owners() {
    exercise(
        r#"
        fn probe() -> Int {
            let mut byte = 200_u8;
            let mut factor = -1.25;
            let update = || { (byte, factor) *= (2_u8, -2.0); };
            let read = || { if byte == 144_u8 && factor == 2.5 { 73 } else { 0 } };
            update();
            read()
        }
    "#,
        None,
    );
}

#[test]
fn copies_retain_the_numeric_owner_after_the_defining_frame() {
    exercise(
        r#"
        fn make() -> fn() -> UInt64 {
            let mut visits = 71_u64;
            || { visits += 1_u64; visits }
        }
        fn probe() -> Int {
            let first = make();
            let other = first;
            assert_eq(first(), 72_u64);
            if other() == 73_u64 { 73 } else { 0 }
        }
    "#,
        None,
    );
}

#[test]
fn unwinding_releases_shared_numeric_captures() {
    exercise(
        r#"
        fn probe() -> Int {
            let mut number = -1.5;
            let update = || { number *= -2.0; assert(number != 3.0, "capture marker"); };
            update();
            0
        }
    "#,
        Some("capture marker"),
    );
}

#[test]
fn numeric_accessors_keep_their_payload_witnesses_and_do_not_own_borrows() {
    for (binding, expected) in [
        ("let mut n = 7_u64;", Some(TypeId::U64)),
        ("let mut n = 12_i8;", Some(TypeId::I8)),
        ("let mut n = 1.5;", Some(TypeId::FLOAT)),
        ("let mut n: Float32 = 1.5;", Some(TypeId::F32)),
        ("let mut n = 7_u64; let borrowed = &n;", None),
        ("let mut n = 7_u128;", None),
    ] {
        let source = format!("fn probe() {{ {binding} let read = || n; read(); }}");
        for module in modules(&source) {
            let probe = module
                .get_function(module.find_function_by_name("probe").unwrap())
                .unwrap();
            let start = probe.bytecode_offset as usize;
            let instructions = bytecode::decode_instructions(
                &module.bytecode[start..start + probe.bytecode_length as usize],
            )
            .unwrap();
            let mut owners = 0;
            let mut accessors = 0;
            let mut unsupported = 0;
            for instruction in instructions {
                if let Instruction::NewClosure {
                    captures,
                    capture_types: Some(types),
                    owns_captures,
                    ..
                } = instruction
                {
                    assert_eq!(captures.len(), 1);
                    let [Some(ty)] = types.as_slice() else {
                        panic!("missing capture type")
                    };
                    if let Some(payload) = expected {
                        assert!(owns_captures);
                        match ty {
                            TypeRef::Tuple(fields) => {
                                assert_eq!(fields.as_slice(), &[TypeRef::Concrete(payload)]);
                                owners += 1;
                            }
                            TypeRef::Function {
                                params,
                                return_type,
                                ..
                            } => {
                                assert_eq!(
                                    params.as_slice(),
                                    &[TypeRef::Concrete(TypeId::BOOL), TypeRef::Concrete(payload)]
                                );
                                assert_eq!(**return_type, TypeRef::Concrete(payload));
                                accessors += 1;
                            }
                            other => panic!("unexpected owner {other:?}"),
                        }
                    } else {
                        assert!(!owns_captures);
                        unsupported += 1;
                    }
                }
            }
            assert_eq!(
                (owners, accessors, unsupported),
                if expected.is_some() {
                    (1, 1, 0)
                } else {
                    (0, 0, 1)
                }
            );
        }
    }
}

#[test]
fn compound_tuple_drops_the_temporary_even_without_captures() {
    exercise(
        r#"
        fn probe() -> Int {
            let mut byte = 200_u8;
            let mut factor = -1.25;
            (byte, factor) *= (2_u8, -2.0);
            if byte == 144_u8 && factor == 2.5 { 73 } else { 0 }
        }
        "#,
        None,
    );
}

#[test]
fn compound_tuple_observes_a_named_source_and_calls_the_producer_once() {
    exercise(
        r#"
        static mut CALLS: Int = 0;
        fn once() -> (Int, Int) { CALLS += 1; (1, 2) }
        fn probe() -> Int {
            let pair = (3, 4);
            let mut x = 0;
            let mut y = 3;
            (x, y) += pair;
            (x, y) += pair;
            CALLS = 0;
            (x, y) += once();
            if x == 7 && y == 13 && pair.0 == 3 && pair.1 == 4 && CALLS == 1 { 73 } else { 0 }
        }
        "#,
        None,
    );
}

#[test]
fn failed_second_operation_releases_the_tuple_owner() {
    exercise(
        r#"
        fn probe() -> Int {
            let mut x = 12;
            let mut y = 5;
            (x, y) /= (2, 0);
            0
        }
        "#,
        Some("Division by zero"),
    );
}

#[test]
fn compound_tuple_takes_a_snapshot_before_reusing_both_targets() {
    exercise(
        r#"
        fn probe() -> Int {
            let mut x = 3;
            let mut y = 70;
            (x, y) += (y, x);
            if x == 73 && y == 73 { 73 } else { 0 }
        }
        "#,
        None,
    );
}

#[test]
fn compound_wildcard_retires_its_owned_payload() {
    exercise(
        r#"
        fn probe() -> Int {
            let mut x = 1;
            (x, _) += (72, (10, 11));
            x
        }
        "#,
        None,
    );
}
