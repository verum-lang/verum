//! A shared scalar cast must retain its register and its access rights.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::VbcCodegen,
    deserialize::deserialize_module_validated,
    interpreter::{Interpreter, InterpreterError, InterpreterResult},
    serialize::serialize_module,
    value::{Capabilities, Value},
};

fn execute(source: &str) -> InterpreterResult<Value> {
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    let entry = wire.find_function_by_name("main").unwrap();
    Interpreter::new(wire.into()).execute_function(entry)
}

#[test]
fn shared_scalar_cast_allows_reading_the_original_slot() {
    for borrow in ["&", "&checked", "&unsafe"] {
        let result = execute(&format!(
            r#"
            fn main() -> Int {{
                let original = 73;
                let reader = {borrow} original;
                let address = reader as &unsafe Int;
                unsafe {{ *address }}
            }}
        "#
        ));
        assert_eq!(result.unwrap().try_as_i64(), Some(73), "{borrow}");
    }
}

#[test]
fn a_cast_cannot_grant_write_access_to_a_shared_scalar() {
    for borrow in ["&", "&checked", "&unsafe"] {
        for store in [
            "*address = 11",
            r#"@intrinsic("store_byte", address, 11)"#,
            r#"@intrinsic("store_i32", address, 11)"#,
            r#"@intrinsic("store_i64", address, 11)"#,
        ] {
            let result = execute(&format!(
                r#"
            fn main() -> Int {{
                let original = 73;
                let reader = {borrow} original;
                let address = reader as &unsafe mut Int;
                unsafe {{ {store}; }}
                original
            }}
        "#
            ));
            assert!(
                matches!(result, Err(InterpreterError::CapabilityDenied { required, actual })
                if required == u64::from(Capabilities::WRITE)
                && actual == u64::from(Capabilities::READ_ONLY.0)),
                "{borrow} {store}: {result:?}"
            );
        }
    }
}

#[test]
fn an_exclusive_scalar_cast_can_update_the_original_slot() {
    for borrow in ["&mut", "&checked mut", "&unsafe mut"] {
        for (ty, initial, store, expected) in [
            ("Int", "73", "*address = 11", 11),
            (
                "Byte",
                "1_u8",
                r#"@intrinsic("store_byte", address, 254)"#,
                254,
            ),
            (
                "Int32",
                "1_i32",
                r#"@intrinsic("store_i32", address, -42)"#,
                -42,
            ),
            ("Int", "11", r#"@intrinsic("store_i64", address, 73)"#, 73),
        ] {
            let result = execute(&format!(
                r#"
                fn main() -> Int {{
                    let mut original: {ty} = {initial};
                    let writer = {borrow} original;
                    let address = writer as &unsafe mut {ty};
                    unsafe {{ {store}; }}
                    original as Int
                }}
                "#
            ));
            assert_eq!(
                result.unwrap().try_as_i64(),
                Some(expected),
                "{borrow} {store}"
            );
        }
    }
}

#[test]
fn narrow_casts_load_the_declared_native_width() {
    for borrow in ["&", "&checked", "&unsafe"] {
        for (ty, initial, op, expected) in [
            ("Byte", "254_u8", "load_byte", 254),
            ("Int32", "-42_i32", "load_i32", -42),
        ] {
            let result = execute(&format!(
                r#"
                fn main() -> Int {{
                    let original: {ty} = {initial};
                    let reader = {borrow} original;
                    let address = reader as &unsafe {ty};
                    unsafe {{ @intrinsic("{op}", address) }}
                }}
            "#
            ));
            assert_eq!(
                result.unwrap().try_as_i64(),
                Some(expected),
                "{borrow} {ty}"
            );
        }
    }
}

#[test]
fn retrying_compare_exchange_reborrows_the_original_word() {
    for (setup, target, result) in [
        ("", "&mut *ptr", 73),
        ("let mut copy = *ptr;", "&mut copy", 13),
    ] {
        let value = execute(&format!(
            r#"
            @intrinsic("atomic_cas_u32")
            fn atomic_cas_u32(ptr:*mut UInt32, expected:UInt32, desired:UInt32,
                              success_order:UInt8, failure_order:UInt8) -> (UInt32, Bool);
            fn store(ptr:&mut UInt32) -> Bool {{
                {setup}
                let mut expected = 0_u32;
                loop {{
                    let (old, success) = atomic_cas_u32({target}, expected, 73_u32, 4_u8, 0_u8);
                    if success {{ return expected == 13_u32 && old == expected; }}
                    if expected != 0_u32 || old != 13_u32 {{ return false; }}
                    expected = old;
                }}
            }}
            fn main() -> Int {{
                let mut n = 13_u32;
                if !store(&mut n) {{ return 0; }}
                n as Int
            }}
            "#
        ))
        .unwrap();
        assert_eq!(value.try_as_i64(), Some(result), "{target}");
    }
}

#[test]
fn register_and_record_field_atomics_work_across_call_boundaries_on_source_and_wire() {
    let source = r#"
        @intrinsic("atomic_load_u32")
        fn atomic_load_u32(ptr: *const UInt32, order: UInt8) -> UInt32;
        @intrinsic("atomic_store_u32")
        fn atomic_store_u32(ptr: *mut UInt32, val: UInt32, order: UInt8);
        @intrinsic("atomic_cas_u32")
        fn atomic_cas_u32(ptr: *mut UInt32, expected: UInt32, desired: UInt32,
                          success_order: UInt8, failure_order: UInt8) -> (UInt32, Bool);

        type Counter is { guard: UInt32, count: UInt32 };

        fn bump_u32(ptr: *mut UInt32, delta: UInt32) -> UInt32 {
            let cur = atomic_load_u32(ptr as *const UInt32, 1_u8);
            let (old, ok) = atomic_cas_u32(ptr, cur, cur + delta, 3_u8, 0_u8);
            if !ok || old != cur { return 0_u32; }
            atomic_store_u32(ptr, cur + delta + 1_u32, 2_u8);
            atomic_load_u32(ptr as *const UInt32, 1_u8)
        }

        fn main() -> Int {
            let mut local: UInt32 = 10_u32;
            let a = bump_u32(&mut local as *mut UInt32, 20_u32);
            if a != 31_u32 || local != 31_u32 { return 1; }

            let mut counter = Counter { guard: 99_u32, count: 11_u32 };
            let b = bump_u32(&mut counter.count as *mut UInt32, 30_u32);
            if b != 42_u32 || counter.count != 42_u32 || counter.guard != 99_u32 { return 2; }

            (a + b) as Int
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let original = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&original).unwrap()).unwrap();
    for (layer, module) in [("source", original), ("wire", wire)] {
        let entry = module.find_function_by_name("main").unwrap();
        let res = Interpreter::try_new_validated(module.into())
            .unwrap()
            .execute_function(entry)
            .unwrap();
        assert_eq!(res.try_as_i64(), Some(73), "{layer}");
    }
}

#[test]
fn escaped_exposed_scalar_pointer_fails_closed_with_use_after_free() {
    let source = r#"
        @intrinsic("atomic_load_u32")
        fn atomic_load_u32(ptr: *const UInt32, order: UInt8) -> UInt32;

        fn escape_local() -> *mut UInt32 {
            let mut local: UInt32 = 42_u32;
            &mut local as *mut UInt32
        }

        fn main() -> Int {
            let dangling = escape_local();
            atomic_load_u32(dangling as *const UInt32, 1_u8) as Int
        }
    "#;
    let result = execute(source);
    assert!(
        matches!(
            result,
            Err(InterpreterError::CbgrViolation {
                kind: verum_vbc::interpreter::CbgrViolationKind::UseAfterFree,
                ..
            })
        ),
        "escaped exposed scalar pointer must fail with UseAfterFree, got {result:?}"
    );
}

#[test]
fn exposed_scalar_width_mismatch_fails_closed_before_host_access() {
    let source = r#"
        @intrinsic("atomic_load_u64")
        fn atomic_load_u64(ptr: *const UInt64, order: UInt8) -> UInt64;

        fn main() -> Int {
            let mut narrow: UInt32 = 42_u32;
            let raw = &mut narrow as *mut UInt32 as *const UInt64;
            atomic_load_u64(raw, 1_u8) as Int
        }
    "#;
    let result = execute(source);
    assert!(
        matches!(result, Err(InterpreterError::InvalidOperand { .. })),
        "64-bit load from 32-bit exposed scalar must fail with InvalidOperand, got {result:?}"
    );
}

#[test]
fn atomic_operations_reject_heap_objects_non_integer_operands_and_non_integer_64bit_slots() {
    use verum_vbc::bytecode::encode_instruction;
    use verum_vbc::instruction::{CbgrSubOpcode, Instruction, Reg};
    use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
    use verum_vbc::types::TypeId;

    let mut module = VbcModule::new("t2234_negative_controls".into());
    let mut add_fn = |name: &str, body: &[Instruction]| {
        let mut d = FunctionDescriptor::new(module.strings.intern(name));
        d.id = FunctionId(module.functions.len() as u32);
        d.register_count = 6;
        d.bytecode_offset = module.bytecode.len() as u32;
        for ins in body {
            encode_instruction(ins, &mut module.bytecode);
        }
        d.bytecode_length = module.bytecode.len() as u32 - d.bytecode_offset;
        module.functions.push(d);
    };
    add_fn("load8", &[
        Instruction::AtomicLoad { dst: Reg(4), ptr: Reg(0), ordering: 1, size: 8 },
        Instruction::Ret { value: Reg(4) },
    ]);
    add_fn("store8", &[
        Instruction::AtomicStore { ptr: Reg(0), val: Reg(1), ordering: 2, size: 8 },
        Instruction::RetV,
    ]);
    add_fn("cas8", &[
        Instruction::AtomicCas {
            dst: Reg(4), ptr: Reg(0), expected: Reg(1), desired: Reg(2), ordering: 3, size: 8,
        },
        Instruction::Ret { value: Reg(4) },
    ]);
    add_fn("field0", &[
        Instruction::CbgrExtended {
            sub_op: CbgrSubOpcode::RefField as u8,
            operands: vec![4, 0, 0],
        },
        Instruction::Ret { value: Reg(4) },
    ]);

    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    let mut vm = Interpreter::try_new_validated(wire.into()).unwrap();
    let call = |vm: &mut Interpreter, name: &str, args: &[Value]| {
        let id = vm.state.module.find_function_by_name(name).unwrap();
        vm.execute_function_with_args(id, args)
    };

    // 1. Live managed heap ObjectHeader pointer rejected as TypeMismatch.
    let obj = vm.state.heap.alloc(TypeId(40_001), 16).unwrap();
    unsafe {
        let slots = obj.data_ptr().cast::<Value>();
        slots.write(Value::from_bool(true));
        slots.add(1).write(Value::from_i64(7));
    }
    let obj_ptr = Value::from_ptr(obj.as_ptr());
    assert!(matches!(call(&mut vm, "load8", &[obj_ptr]), Err(InterpreterError::TypeMismatch { .. })));
    assert!(matches!(call(&mut vm, "store8", &[obj_ptr, Value::from_i64(1)]), Err(InterpreterError::TypeMismatch { .. })));

    // 2. 64-bit ValueField holding Bool rejected by atomic_store/load/cas as TypeMismatch.
    let bool_field = call(&mut vm, "field0", &[obj_ptr]).unwrap();
    assert!(matches!(
        call(&mut vm, "store8", &[bool_field, Value::from_i64(9)]),
        Err(InterpreterError::TypeMismatch { .. })
    ));
    assert!(matches!(
        call(&mut vm, "load8", &[bool_field]),
        Err(InterpreterError::TypeMismatch { .. })
    ));

    // 3. Non-integer operands to AtomicStore and AtomicCas fail with TypeMismatch (no host panic).
    let int_obj = vm.state.heap.alloc(TypeId(40_001), 8).unwrap();
    unsafe { int_obj.data_ptr().cast::<Value>().write(Value::from_i64(10)); }
    let int_field = call(&mut vm, "field0", &[Value::from_ptr(int_obj.as_ptr())]).unwrap();
    assert!(matches!(
        call(&mut vm, "store8", &[int_field, Value::from_bool(true)]),
        Err(InterpreterError::TypeMismatch { .. })
    ));
    assert!(matches!(
        call(&mut vm, "cas8", &[int_field, Value::from_bool(false), Value::from_i64(1)]),
        Err(InterpreterError::TypeMismatch { .. })
    ));
    assert!(matches!(
        call(&mut vm, "cas8", &[int_field, Value::from_i64(10), Value::from_f64(2.5)]),
        Err(InterpreterError::TypeMismatch { .. })
    ));
}
