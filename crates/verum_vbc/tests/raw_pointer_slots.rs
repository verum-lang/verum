//! Pointer slots carry native addresses. A managed slot still holds a VBC value.
#![cfg(feature = "codegen")]
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, Value, VbcError, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    instruction::MemSubOpcode,
    interpreter::{Interpreter, InterpreterError},
    serialize::serialize_module,
};

fn compile(source: &str) -> VbcModule {
    let unit = Parser::new(source).parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new("slots").with_validation())
        .compile_module(&unit)
        .unwrap()
}

fn images(source: &str) -> [VbcModule; 2] {
    let code = compile(source);
    let wire = deserialize_module_validated(&serialize_module(&code).unwrap()).unwrap();
    [code, wire]
}

fn check_loads(module: &VbcModule, name: &str, expected: usize, null_test: bool) {
    let id = module
        .find_function_by_name(&format!("slots.{name}"))
        .unwrap();
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    let ops =
        decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize]).unwrap();
    let count = ops
        .iter()
        .filter(|op| {
            matches!(op, Instruction::MemExtended { sub_op,.. }
        if *sub_op == MemSubOpcode::DerefRawPtr as u8)
        })
        .count();
    assert_eq!(count, expected, "{name}: {ops:?}");
    if null_test {
        assert!(
            ops.iter()
                .any(|op| matches!(op,Instruction::MemExtended {sub_op,..}
            if *sub_op == MemSubOpcode::PtrIsNull as u8)),
            "{name}: {ops:?}"
        );
    }
    if expected == 0 {
        assert!(
            ops.iter()
                .any(|op| matches!(op, Instruction::ChkRef { .. })),
            "{name}: {ops:?}"
        );
    }
}

#[test]
fn a_null_pointer_slot_is_distinct_from_its_nonnull_address() {
    let source = r#"
        fn direct(p: *const *const Byte) -> Bool { unsafe { (*p).is_null() } }
        fn local(p: *const *const Byte) -> Bool { unsafe { let q: *const Byte = *p; q.is_null() } }
        fn query(p: *const *const Byte) -> Bool { unsafe { @intrinsic("ptr_is_null", *p) } }
        fn indexed(p: *const *const Byte) -> Bool { unsafe { (*p.offset(1)).is_null() } }
    "#;
    let mut byte = 73_u8;
    let address = std::ptr::from_mut(&mut byte);
    for image in images(source) {
        let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
        for name in ["direct", "local", "query", "indexed"] {
            check_loads(&image, name, 1, true);
            let id = image
                .find_function_by_name(&format!("slots.{name}"))
                .unwrap();
            for empty in [false, true] {
                let mut table = if empty {
                    [std::ptr::null_mut(), address]
                } else {
                    [address, std::ptr::null_mut()]
                };
                let slots = Value::from_ptr(table.as_mut_ptr());
                let answer = vm.execute_function_with_args(id, &[slots]).unwrap();
                assert_eq!(
                    answer.try_as_bool(),
                    Some(empty ^ (name == "indexed")),
                    "{name}"
                );
            }
        }
    }
}

#[test]
fn pointer_depth_selects_one_native_load_per_slot_and_the_final_byte_width() {
    let source = r#"
        fn two(p: *const *mut Byte) -> Int { unsafe { **p as Int } }
        fn three(p: *const *const *mut Byte) -> Int { unsafe { ***p as Int } }
    "#;
    let mut bytes = [201_u8, 17, 13, 11, 41, 43, 23, 3];
    let mut first = bytes.as_mut_ptr();
    let mut second = std::ptr::from_mut(&mut first);
    for image in images(source) {
        let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
        for (name, depth, pointer) in [
            ("two", 1, Value::from_ptr(second)),
            ("three", 2, Value::from_ptr(std::ptr::from_mut(&mut second))),
        ] {
            check_loads(&image, name, depth, false);
            let id = image
                .find_function_by_name(&format!("slots.{name}"))
                .unwrap();
            let value = vm.execute_function_with_args(id, &[pointer]).unwrap();
            assert_eq!(value.try_as_i64(), Some(201), "{name}");
        }
    }
}

#[test]
fn borrowing_a_pointer_local_keeps_the_register_grant() {
    let source = r#"
        fn observe(p: &*const Byte) -> Bool { (*p).is_null() }
        fn managed(p: *const Byte) -> Bool { observe(&p) }
        fn local(p: *const Byte) -> Bool { unsafe { let q: &unsafe *const Byte = &unsafe p; (*q).is_null() } }
    "#;
    let mut byte = 73_u8;
    for image in images(source) {
        check_loads(&image, "observe", 0, true);
        let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
        for name in ["managed", "local"] {
            let id = image
                .find_function_by_name(&format!("slots.{name}"))
                .unwrap();
            for ptr in [std::ptr::null_mut(), std::ptr::from_mut(&mut byte)] {
                let value = vm
                    .execute_function_with_args(id, &[Value::from_ptr(ptr)])
                    .unwrap();
                assert_eq!(value.try_as_bool(), Some(ptr.is_null()), "{name}");
            }
        }
    }
}

#[test]
fn a_null_slot_address_cannot_supply_a_null_pointer_value() {
    let source = "fn first(p: *const *const Byte) -> Bool { unsafe { (*p).is_null() } }";
    for image in images(source) {
        let id = image.find_function_by_name("slots.first").unwrap();
        let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
        assert!(
            matches!(vm.execute_function_with_args(id,&[Value::nil()]),Err(InterpreterError::NullPointerAt {site,..}) if site.ends_with("first"))
        );
        let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
        assert!(
            matches!(vm.execute_function_with_args(id,&[Value::from_u128(1_u128<<75)]),
            Err(InterpreterError::InvalidOperand {message}) if message.contains("slot address"))
        );
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert!(matches!(
            vm.execute_function_with_args(id, &[Value::from_bool(false)]),
            Err(InterpreterError::TypeMismatch {
                operation: "DerefRawPtr",
                ..
            })
        ));
    }
}

#[test]
fn nullity_inspects_the_address_and_keeps_borrowed_zero_nonnull() {
    let source = r#"
        fn test_address(p: *const Byte) -> Bool { unsafe { p.is_null() } }
        fn test_local(value: Byte) -> Bool {
            unsafe {
                let p: *const Byte = &value as *const Byte;
                p.is_null()
            }
        }
    "#;
    for image in images(source) {
        let address = image.find_function_by_name("slots.test_address").unwrap();
        let local = image.find_function_by_name("slots.test_local").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        for null in [Value::nil(), Value::from_i64(0)] {
            assert_eq!(
                vm.execute_function_with_args(address, &[null])
                    .unwrap()
                    .try_as_bool(),
                Some(true)
            );
        }
        assert_eq!(
            vm.execute_function_with_args(local, &[Value::from_i64(0)])
                .unwrap()
                .try_as_bool(),
            Some(false)
        );
        assert!(matches!(
            vm.execute_function_with_args(address, &[Value::from_bool(false)]),
            Err(InterpreterError::TypeMismatch {
                operation: "PtrIsNull",
                ..
            })
        ));
    }
}

#[test]
fn slot_load_requires_exactly_two_valid_registers() {
    let module = compile("fn first(p: *const *const Byte) -> Bool { unsafe { (*p).is_null() } }");
    let id = module.find_function_by_name("slots.first").unwrap();
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    let end = start + f.bytecode_length as usize;
    let mut ops = decode_instructions(&module.bytecode[start..end]).unwrap();
    let index = ops
        .iter()
        .position(|op| {
            matches!(op, Instruction::MemExtended { sub_op,.. }
        if *sub_op == MemSubOpcode::DerefRawPtr as u8)
        })
        .unwrap();

    let mut check = |operands| {
        let mut module = module.clone();
        ops[index] = Instruction::MemExtended {
            sub_op: MemSubOpcode::DerefRawPtr as u8,
            operands,
        };
        let offset = module.bytecode.len() as u32;
        verum_vbc::bytecode::encode_instructions(&ops, &mut module.bytecode);
        let length = module.bytecode.len() as u32 - offset;
        let f = module.get_function_mut(id).unwrap();
        f.bytecode_offset = offset;
        f.bytecode_length = length;
        verum_vbc::validate::validate_module(&module)
    };
    check(vec![1, 0]).unwrap();
    assert!(matches!(
        check(vec![1]),
        Err(VbcError::UnexpectedEof { .. })
    ));
    assert!(
        matches!(check(vec![1,0,0]), Err(VbcError::InvalidInstructionEncoding {reason,..})
        if reason == "trailing DerefRawPtr operands")
    );
    for bad in [vec![1, 127], vec![127, 0]] {
        assert!(matches!(
            check(bad),
            Err(VbcError::RegisterOutOfBounds { reg: 127, .. })
        ));
    }
}

#[test]
fn a_local_word_has_an_address_independent_of_its_contents() {
    let source = r#"
        fn probe() -> Int {
            let zero: USize = 0;
            let one: USize = 1;
            let first = unsafe { &zero as *const USize };
            let second = unsafe { &one as *const USize };
            if second.is_null() { return 21; }
            if first.is_null() { return 20; }
            73
        }
    "#;
    for image in images(source) {
        let id = image.find_function_by_name("slots.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn a_raw_word_is_never_a_reference_format() {
    let source = r#"
        fn raw(value: Int) -> &unsafe Byte { unsafe { value as &unsafe Byte } }
        fn check_word(value: Int) -> Bool {
            let ptr = unsafe { raw(value) as &unsafe Int };
            if ptr.is_null() { return value == 0; }
            (ptr as Int) == value
        }
        fn probe() -> Int {
            if !check_word(0) { return 10; }
            if !check_word(42) { return 11; }
            if !check_word(-77) { return 12; }
            73
        }
    "#;
    for image in images(source) {
        for name in ["raw", "check_word"] {
            let id = image.find_function_by_name(&format!("slots.{name}")).unwrap();
            let f = image.get_function(id).unwrap();
            let start = f.bytecode_offset as usize;
            let ops = decode_instructions(&image.bytecode[start..start + f.bytecode_length as usize]).unwrap();
            assert!(!ops.iter().any(|op| matches!(op, Instruction::CbgrExtended { sub_op, .. }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::ToRawPtr as u8)), "{name}: {ops:?}");
        }
        let id = image.find_function_by_name("slots.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn local_pointer_alias_out_parameter_addresses_its_slot_and_enforces_mutability() {
    let source = r#"
        type Handle is *mut Byte;
        fn write_out(out: *mut Handle, target: Handle) -> Bool {
            unsafe {
                if out.is_null() { return false; }
                *out = target;
                true
            }
        }
        fn probe_writable(target: *mut Byte) -> Int {
            let mut handle: Handle = 0 as *mut Byte;
            if !handle.is_null() { return 1; }
            let out: *mut Handle = unsafe { &mut handle as *mut Handle };
            if out.is_null() { return 2; }
            if !write_out(out, target) { return 3; }
            if handle.is_null() { return 4; }
            unsafe { (*handle) as Int }
        }
        fn probe_param(mut handle: Handle, target: *mut Byte) -> Int {
            if !handle.is_null() { return 20; }
            let out: *mut Handle = unsafe { &mut handle as *mut Handle };
            if out.is_null() { return 21; }
            if !write_out(out, target) { return 22; }
            if handle.is_null() { return 23; }
            unsafe { (*handle) as Int }
        }
        fn probe_null_address_and_value() -> Int {
            let null_ptr: Handle = 0 as *mut Byte;
            if !null_ptr.is_null() { return 10; }
            let slot: *const Handle = unsafe { &null_ptr as *const Handle };
            if slot.is_null() { return 11; }
            if !unsafe { (*slot).is_null() } { return 12; }
            73
        }
        fn probe_readonly_write(target: *mut Byte) -> Int {
            let ro_handle: Handle = 0 as *mut Byte;
            let ro = unsafe { &ro_handle as *const Handle as *mut Handle };
            unsafe { *ro = target; }
            0
        }
    "#;
    let mut cell = 73_u8;
    let target = Value::from_ptr(std::ptr::from_mut(&mut cell));
    for image in images(source) {
        // Pin bytecode: `&mut handle as *mut Handle` must emit RefLocal + ToRawPtr.
        let id = image.find_function_by_name("slots.probe_writable").unwrap();
        let f = image.get_function(id).unwrap();
        let start = f.bytecode_offset as usize;
        let ops = decode_instructions(&image.bytecode[start..start + f.bytecode_length as usize]).unwrap();
        assert!(
            ops.iter().any(|op| matches!(op, Instruction::RefLocal { .. })),
            "pointer local `&mut handle` must emit RefLocal, got: {ops:?}"
        );
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Instruction::CbgrExtended { sub_op, .. }
                    if *sub_op == verum_vbc::instruction::CbgrSubOpcode::ToRawPtr as u8
            )),
            "cast `&mut handle as *mut Handle` must emit ToRawPtr, got: {ops:?}"
        );

        let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
        assert_eq!(
            vm.execute_function_with_args(id, &[target])
                .unwrap()
                .try_as_i64(),
            Some(73)
        );

        let param_id = image.find_function_by_name("slots.probe_param").unwrap();
        let pf = image.get_function(param_id).unwrap();
        let pstart = pf.bytecode_offset as usize;
        let pops = decode_instructions(&image.bytecode[pstart..pstart + pf.bytecode_length as usize]).unwrap();
        assert!(
            pops.iter().any(|op| matches!(op, Instruction::RefLocal { .. })),
            "pointer parameter `&mut handle` must emit RefLocal, got: {pops:?}"
        );
        assert_eq!(
            vm.execute_function_with_args(param_id, &[Value::from_ptr(std::ptr::null_mut::<u8>()), target])
                .unwrap()
                .try_as_i64(),
            Some(73)
        );

        let null_id = image
            .find_function_by_name("slots.probe_null_address_and_value")
            .unwrap();
        assert_eq!(
            vm.execute_function(null_id).unwrap().try_as_i64(),
            Some(73)
        );

        let ro_id = image
            .find_function_by_name("slots.probe_readonly_write")
            .unwrap();
        let mut ro_vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert!(
            ro_vm.execute_function_with_args(ro_id, &[target]).is_err(),
            "writing through an immutable borrow of a pointer local must be rejected"
        );
    }
}
