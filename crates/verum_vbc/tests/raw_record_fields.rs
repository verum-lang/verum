//! Record projections use the allocation that owns their inline storage.
#![cfg(feature = "codegen")]

use verum_ast::{ExprKind, FunctionBody, ItemKind, expr::ResolvedCallTarget};
use verum_common::Shared;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
    validate::validate_module,
    value::Value,
};

#[test]
fn indexing_a_foreign_inline_array_does_not_read_a_managed_slot() {
    let record = "@repr(C) type Payload is { lead: Byte, words: [UInt32; 2], tail: Byte };";
    for body in [
        "fn change(p: *mut Payload, i: Int) { unsafe { (*p).words[i] = 77_u32; } }",
        "fn change(p: *mut Payload, i: Int) { let item = unsafe { &mut *p }; item.words[i] = 77_u32; }",
    ] {
        let ast = Parser::new(&format!("{record}\n{body}"))
            .parse_module()
            .unwrap();
        let error = VbcCodegen::new().compile_module(&ast).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("foreign field words requires an aggregate value projection"),
            "{error}"
        );
    }

    let source = format!(
        "{record}\n{}",
        r#"
        fn managed(i: Int) -> Int {
            let mut item = Payload { lead: 9_u8, words: [11_u32, 13_u32], tail: 7_u8 };
            item.words[i] = 73_u32;
            if item.lead == 9_u8 && item.tail == 7_u8 && item.words[0] == 11_u32 {
                item.words[1] as Int
            } else { 1 }
        }
    "#
    );
    let module = VbcCodegen::new()
        .compile_module(&Parser::new(&source).parse_module().unwrap())
        .unwrap();
    let restored =
        verum_vbc::deserialize::deserialize_module_validated(&serialize_module(&module).unwrap())
            .unwrap();
    for image in [module, restored] {
        let entry = image.find_function_by_name("managed").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let result = vm
            .execute_function_with_args(entry, &[Value::from_i64(1)])
            .unwrap();
        assert_eq!(result.try_as_i64(), Some(73));
    }
}

#[test]
fn same_named_record_declarations_keep_their_own_foreign_layouts() {
    use verum_vbc::codegen::ItemFailurePolicy;
    use verum_vbc::deserialize::deserialize_module_validated;

    let narrow = Parser::new(r#"module narrow;
        @repr(C) type Fields is { tag: Byte, left: Int32 };
        fn address(p: *mut Fields) -> *mut Int32 { unsafe { &mut (*p).left as *mut Int32 } }
    "#).parse_module().unwrap();
    let wide = Parser::new(r#"module wide;
        @repr(C) type Fields is { tag: Int64, left: Int32 };
        fn address(p: *mut Fields) -> *mut Int32 { unsafe { &mut (*p).left as *mut Int32 } }
    "#).parse_module().unwrap();
    let plain = Parser::new(r#"module marshalled;
        type Fields is { tag: Byte, left: Int32 };
        extern "C" { fn consume(value: *mut Fields); }
        fn address(p: *mut Fields) -> *mut Int32 { unsafe { &mut (*p).left as *mut Int32 } }
    "#).parse_module().unwrap();
    for units in [[&narrow, &wide, &plain], [&plain, &wide, &narrow]] {
        let mut codegen = VbcCodegen::new();
        codegen.initialize();
        codegen.collect_unit_declarations(&units).unwrap();
        codegen.resolve_pending_imports();
        codegen.compile_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
        let module = codegen.finalize_module().unwrap();
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            let entries = [("narrow.address", 4), ("wide.address", 8), ("marshalled.address", 8)]
                .map(|(name, offset)| (image.find_function_by_name(name).unwrap(), offset));
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            let mut storage = [0_u64; 2];
            let base = storage.as_mut_ptr().cast::<u8>();
            for (entry, offset) in entries {
                let field = vm.execute_function_with_args(entry, &[Value::from_ptr(base)]).unwrap();
                assert_eq!(field.as_ptr::<u8>(), base.wrapping_add(offset));
            }
        }
    }
}

#[test]
fn field_addresses_follow_the_storage_of_mixed_width_c_records() {
    use verum_vbc::deserialize::deserialize_module_validated;

    #[repr(C)]
    struct NativeFields { tag: u8, left: i32, right: u64 }

    let source = r#"module mixed_fields;
        @repr(C) type Fields is { tag: Byte, left: Int32, right: UInt64 };
        fn left(p: *mut Fields) -> *mut Int32 { unsafe { &mut (*p).left as *mut Int32 } }
        fn right(p: *mut Fields) -> &UInt64 { unsafe { &(*p).right } }
        fn managed() -> Int {
            let mut item = Fields { tag: 73, left: -31, right: 41_u64 };
            unsafe { *(&mut item.left as *mut Int32) = -123; };
            if item.left == -123 && item.right == 41_u64 { item.tag as Int } else { 1 }
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let loaded = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    let mut older = module.clone();
    older.header.version_minor = verum_vbc::format::FOREIGN_FIELD_ADDRESS_VERSION - 1;
    assert!(validate_module(&older).is_err());
    for image in [module, loaded] {
        let left = image.find_function_by_name("mixed_fields.left").unwrap();
        let right = image.find_function_by_name("mixed_fields.right").unwrap();
        let managed = image.find_function_by_name("mixed_fields.managed").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let mut c = NativeFields { tag: 41, left: -99, right: 43 };
        let raw = Value::from_ptr(&raw mut c);
        for (entry, expected) in [(left, (&raw mut c.left).addr()), (right, (&raw mut c.right).addr())] {
            let field = vm.execute_function_with_args(entry, &[raw]).unwrap();
            assert_eq!(field.as_ptr::<u8>().addr(), expected);
        }
        // The VM also holds headerless records in arrays of VM values.
        let mut slots = [Value::from_i64(41), Value::from_i64(-99), Value::from_i64(43)];
        let base = slots.as_mut_ptr();
        vm.state.cbgr_bridge_extents.insert(base.addr(), std::mem::size_of_val(&slots));
        for (entry, ordinal) in [(left, 1), (right, 2)] {
            let projected = vm.execute_function_with_args(entry, &[Value::from_ptr(base)]).unwrap();
            assert_eq!(projected.as_ptr::<Value>(), base.wrapping_add(ordinal));
        }
        vm.state.cbgr_bridge_extents.remove(&base.addr());
        assert_eq!(vm.execute_function(managed).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn scalar_field_operands_require_two_registers_a_complete_slot_and_a_scalar_type() {
    use verum_vbc::{encoding::ForeignScalarField, instruction::Reg, module::CType};
    let field = ForeignScalarField { slot: 16, offset: 8, kind: CType::U64, is_char: false };
    let encoded = field.encode(Reg(154), Reg(257));
    assert_eq!(ForeignScalarField::decode(&encoded, &mut 0).unwrap(), ([Reg(154), Reg(257)], field));
    for invalid in [CType::Void as u8, CType::StructValue as u8, 0x80 | CType::U64 as u8, 255] {
        let mut bytes = encoded.clone();
        *bytes.last_mut().unwrap() = invalid;
        assert!(ForeignScalarField::decode(&bytes, &mut 0).is_err());
    }
    let unaligned = ForeignScalarField { slot: 15, ..field }.encode(Reg(154), Reg(257));
    assert!(ForeignScalarField::decode(&unaligned, &mut 0).is_err());
    assert!(ForeignScalarField::decode(&encoded[..encoded.len() - 1], &mut 0).is_err());
    let mut extra = encoded;
    extra.push(0);
    assert!(ForeignScalarField::decode(&extra, &mut 0).is_err());
}

#[test]
fn raw_scalar_fields_round_trip_in_foreign_storage_and_in_managed_slots() {
    use verum_vbc::deserialize::deserialize_module_validated;

    #[repr(C)]
    struct Fields { tag: u8, padding: [u8; 3], left: i32, right: u64, guard: u64 }
    let source = r#"module foreign_fields;
        @repr(C) type Fields is { tag: Byte, left: Int32, right: UInt64 };
        fn wide(p: *mut Fields) -> UInt64 { unsafe { (*p).right } }
        fn direct(p: *mut Fields) -> Int {
            unsafe {
                if (*p).left != -99 { return 1; }
                (*p).left = -123;
                (*p).right = 73_u64;
                if (*p).right == 73_u64 { (*p).tag as Int } else { 2 }
            }
        }
        fn reborrow(p: *mut Fields) -> Int {
            let fields = unsafe { &mut *p };
            fields.left += 36;
            fields.right = 31_u64;
            if fields.left == -87 && fields.right == 31_u64 { fields.tag as Int } else { 3 }
        }
        fn managed() -> Int {
            let mut item = Fields { tag: 73, left: -31, right: 41_u64 };
            let borrowed = &mut item;
            borrowed.left = -123;
            if borrowed.left == -123 && borrowed.right == 41_u64 { borrowed.tag as Int } else { 4 }
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let loaded = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    let mut previous = module.clone();
    previous.header.version_minor = verum_vbc::format::FOREIGN_SCALAR_FIELD_VERSION - 1;
    assert!(validate_module(&previous).is_err());
    let wide_bits = 0x7ff9_0000_0000_0029_u64;
    for image in [module, loaded] {
        let [wide, direct, reborrow, managed] = ["wide", "direct", "reborrow", "managed"]
            .map(|name| image.find_function_by_name(&format!("foreign_fields.{name}")).unwrap());
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let mut fields = Fields { tag: 73, padding: [0xcc; 3], left: -99, right: wide_bits, guard: 89 };
        let raw = Value::from_ptr(&raw mut fields);
        assert_eq!(vm.execute_function_with_args(wide, &[raw]).unwrap().as_i64() as u64, wide_bits);
        assert_eq!(vm.execute_function_with_args(direct, &[raw]).unwrap().try_as_i64(), Some(73));
        assert_eq!((fields.tag, fields.padding, fields.left, fields.right, fields.guard), (73, [0xcc; 3], -123, 73, 89));
        assert_eq!(vm.execute_function_with_args(reborrow, &[raw]).unwrap().try_as_i64(), Some(73));
        assert_eq!((fields.tag, fields.padding, fields.left, fields.right, fields.guard), (73, [0xcc; 3], -87, 31, 89));
        assert_eq!(vm.execute_function(managed).unwrap().try_as_i64(), Some(73));

        let mut slots = [73, -99, wide_bits as i64].map(Value::from_i64);
        let address = slots.as_mut_ptr();
        vm.state.cbgr_bridge_extents.insert(address.addr(), std::mem::size_of_val(&slots));
        let bridge = Value::from_ptr(address);
        assert_eq!(vm.execute_function_with_args(wide, &[bridge]).unwrap().as_i64() as u64, wide_bits);
        assert_eq!(vm.execute_function_with_args(direct, &[bridge]).unwrap().try_as_i64(), Some(73));
        assert_eq!(vm.execute_function_with_args(reborrow, &[bridge]).unwrap().try_as_i64(), Some(73));
        assert_eq!(slots.map(|v| v.as_i64()), [73, -87, 31]);
        // Allocator pages are zero-filled before their first typed store.
        // Reading the slot must leave it byte-for-byte unchanged.
        slots[2] = Value::from_bits(0);
        assert_eq!(vm.execute_function_with_args(wide, &[bridge]).unwrap().try_as_i64(), Some(0));
        assert_eq!(slots[2].bits(), 0);
        vm.state.cbgr_bridge_extents.insert(address.addr(), std::mem::size_of_val(&slots) - 1);
        assert!(vm.execute_function_with_args(wide, &[bridge]).is_err());
        vm.state.cbgr_bridge_extents.remove(&address.addr());
    }
}

#[test]
fn foreign_field_scalar_types_preserve_native_values_and_validate_characters() {
    use verum_vbc::deserialize::deserialize_module_validated;

    #[repr(C)]
    struct Scalars { enabled: u8, weight: f32, count: f64, target: *mut u8, letter: u32 }
    let ast = Parser::new(r#"module physical_scalars;
        @repr(C) type Scalars is { enabled: Bool, weight: Float32, count: Float64, target: *mut Byte, letter: Char };
        fn flag(p: *mut Scalars) -> Bool { unsafe { (*p).enabled } }
        fn weight(p: *mut Scalars) -> Float32 { unsafe { (*p).weight } }
        fn count(p: *mut Scalars) -> Float64 { unsafe { (*p).count } }
        fn target(p: *mut Scalars) -> *mut Byte { unsafe { (*p).target } }
        fn letter(p: *mut Scalars) -> Char { unsafe { (*p).letter } }
        fn update(p: *mut Scalars, address: *mut Byte) {
            unsafe {
                (*p).enabled = false;
                (*p).weight = 0.5 as Float32;
                (*p).count = -3.25;
                (*p).target = address;
                (*p).letter = 'Ж';
            }
        }
    "#).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let loaded = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, loaded] {
        let [flag, weight, count, target, letter, update] = ["flag", "weight", "count", "target", "letter", "update"]
            .map(|name| image.find_function_by_name(&format!("physical_scalars.{name}")).unwrap());
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let mut byte = 73_u8;
        let mut fields = Scalars { enabled: 1, weight: -1.5, count: 2.25, target: &raw mut byte, letter: 'λ' as u32 };
        let p = Value::from_ptr(&raw mut fields);
        assert!(vm.execute_function_with_args(flag, &[p]).unwrap().as_bool());
        assert_eq!(vm.execute_function_with_args(weight, &[p]).unwrap().as_f64(), -1.5);
        assert_eq!(vm.execute_function_with_args(count, &[p]).unwrap().as_f64(), 2.25);
        assert_eq!(vm.execute_function_with_args(target, &[p]).unwrap().as_ptr::<u8>(), &raw mut byte);
        assert_eq!(vm.execute_function_with_args(letter, &[p]).unwrap().as_char(), 'λ');
        vm.execute_function_with_args(update, &[p, Value::from_ptr(std::ptr::null_mut::<u8>())]).unwrap();
        assert_eq!((fields.enabled, fields.weight, fields.count, fields.target, fields.letter),
            (0, 0.5, -3.25, std::ptr::null_mut(), 'Ж' as u32));
        fields.letter = 0xd800;
        assert!(vm.execute_function_with_args(letter, &[p]).is_err());
        assert_eq!(fields.letter, 0xd800);

        let mut slots = [Value::from_bits(0); 5];
        let address = slots.as_mut_ptr();
        vm.state.cbgr_bridge_extents.insert(address.addr(), std::mem::size_of_val(&slots));
        let bridge = Value::from_ptr(address);
        assert_eq!(vm.execute_function_with_args(flag, &[bridge]).unwrap().try_as_bool(), Some(false));
        for id in [weight, count] {
            assert_eq!(vm.execute_function_with_args(id, &[bridge]).unwrap().as_f64().to_bits(), 0);
        }
        assert!(vm.execute_function_with_args(target, &[bridge]).unwrap().as_ptr::<u8>().is_null());
        assert_eq!(vm.execute_function_with_args(letter, &[bridge]).unwrap().as_char(), '\0');
        assert!(slots.iter().all(|word| word.bits() == 0));
        slots[2] = Value::from_f64(-0.0);
        let signed = vm.execute_function_with_args(count, &[bridge]).unwrap();
        assert_eq!(signed.as_f64().to_bits(), (-0.0_f64).to_bits());
        assert_eq!(slots[2].bits(), signed.bits());
        vm.state.cbgr_bridge_extents.remove(&address.addr());
    }
}

fn interpreter(body: &str, resolved_calls: bool) -> Interpreter {
    let source = format!(
        "module raw_fields;
         type Record is {{ first: Int, second: Int, third: Int }};
         {body}"
    );
    let mut ast = Parser::new(&source).parse_module().unwrap();
    if resolved_calls {
        for item in &mut ast.items {
            if let ItemKind::Function(function) = &mut item.kind
                && let Some(FunctionBody::Block(block)) = &mut function.body
                && let Some(tail) = &mut block.expr
                && let ExprKind::MethodCall { method, .. } = &tail.kind
            {
                tail.set_resolved_call_target(ResolvedCallTarget::StaticCall {
                    source_method: None,
                    qualified_name: format!("&unsafe Record.{}", method.name).into(),
                    type_prefix_receiver: false,
                    resolver_pinned: false,
                });
            }
        }
    }
    let module = VbcCodegen::with_config(CodegenConfig::new("raw_fields"))
        .compile_module(&ast)
        .unwrap();
    let module = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    validate_module(&module).unwrap();
    Interpreter::new(Shared::new(module).into_arc())
}

#[test]
fn inline_record_reads_and_writes_preserve_adjacent_records() {
    for integer_address in [false, true] {
        let mut vm = interpreter(
            "fn probe(pointer: &unsafe Record) -> Int {
                let record = unsafe { &mut *pointer };
                let old = record.third;
                record.second = 73;
                old + record.second
            }",
            false,
        );
        let mut slots = Box::new([1, 2, 3, 4, 5, 6].map(Value::from_i64));
        let base = slots.as_mut_ptr() as usize;
        vm.state
            .cbgr_bridge_extents
            .insert(base, std::mem::size_of_val(slots.as_ref()));
        let address = base + 3 * std::mem::size_of::<Value>();
        let pointer = if integer_address {
            Value::from_i64(address as i64)
        } else {
            Value::from_ptr(address as *mut u8)
        };
        let entry = vm
            .state
            .module
            .find_function_by_name("raw_fields.probe")
            .unwrap();
        let result = vm.execute_function_with_args(entry, &[pointer]).unwrap();
        assert_eq!(result.try_as_i64(), Some(79));
        assert_eq!(slots.map(|value| value.as_i64()), [1, 2, 3, 4, 73, 6]);
        vm.state.cbgr_bridge_extents.remove(&base);
    }
}

#[test]
fn raw_parameter_arithmetic_preserves_record_stride_and_return_type() {
    for resolved_calls in [false, true] {
        for shift in ["pointer.offset(1)", "pointer.add(1)", "pointer.sub(-1)"] {
            let mut vm = interpreter(
                &format!(
                    "fn shift(pointer: &unsafe Record) -> &unsafe Record {{ {shift} }}
             fn probe(pointer: &unsafe Record) -> Int {{
                 let record = unsafe {{ &mut *shift(pointer) }};
                 record.second = 73;
                 record.third + record.second
             }}"
                ),
                resolved_calls,
            );
            let mut slots = Box::new([1, 2, 3, 4, 5, 6].map(Value::from_i64));
            let base = slots.as_mut_ptr() as usize;
            vm.state
                .cbgr_bridge_extents
                .insert(base, std::mem::size_of_val(slots.as_ref()));
            let entry = vm
                .state
                .module
                .find_function_by_name("raw_fields.probe")
                .unwrap();
            let result = vm
                .execute_function_with_args(entry, &[Value::from_i64(base as i64)])
                .unwrap();
            assert_eq!(result.try_as_i64(), Some(79), "{shift}");
            assert_eq!(slots.map(|value| value.as_i64()), [1, 2, 3, 4, 73, 6]);
            vm.state.cbgr_bridge_extents.remove(&base);
        }
    }
}

#[test]
fn inline_record_field_references_alias_the_declared_slot() {
    let mut vm = interpreter(
        "fn selected(pointer: &unsafe Record) -> &mut Int {
             unsafe { &mut (*pointer).second }
         }
         fn probe(pointer: &unsafe mut Record) -> Int {
             let field = selected(pointer);
             *field = 73;
             unsafe { (*pointer).second + (*pointer).third }
         }",
        false,
    );
    let mut slots = Box::new([1, 2, 3, 4, 5, 6].map(Value::from_i64));
    let base = slots.as_mut_ptr() as usize;
    vm.state
        .cbgr_bridge_extents
        .insert(base, std::mem::size_of_val(slots.as_ref()));
    let address = base + 3 * std::mem::size_of::<Value>();
    let entry = vm
        .state
        .module
        .find_function_by_name("raw_fields.probe")
        .unwrap();
    let value = vm
        .execute_function_with_args(entry, &[Value::from_i64(address as i64)])
        .unwrap();
    assert_eq!(value.try_as_i64(), Some(79));
    assert_eq!(slots.map(|value| value.as_i64()), [1, 2, 3, 4, 73, 6]);
    vm.state.cbgr_bridge_extents.remove(&base);
}

#[test]
fn inline_record_projection_rejects_truncated_and_misaligned_storage() {
    for body in [
        "fn probe(pointer: &unsafe Record) -> Int { unsafe { (*pointer).third } }",
        "fn probe(pointer: &unsafe mut Record) -> Int { unsafe { (*pointer).third = 73; } 73 }",
        "fn probe(pointer: &unsafe mut Record) -> Int {
             let field = unsafe { &mut (*pointer).third }; *field = 73; 73
         }",
    ] {
        for offset in [1, 16] {
            let mut vm = interpreter(body, false);
            let mut slots = Box::new([1, 2, 3].map(Value::from_i64));
            let base = slots.as_mut_ptr() as usize;
            vm.state
                .cbgr_bridge_extents
                .insert(base, std::mem::size_of_val(slots.as_ref()));
            let pointer = Value::from_ptr((base + offset) as *mut u8);
            let entry = vm
                .state
                .module
                .find_function_by_name("raw_fields.probe")
                .unwrap();
            assert!(vm.execute_function_with_args(entry, &[pointer]).is_err());
            assert_eq!(slots.map(|value| value.as_i64()), [1, 2, 3]);
            vm.state.cbgr_bridge_extents.remove(&base);
        }
    }
}

#[test]
fn inline_record_projection_requires_a_live_allocation() {
    let mut vm = interpreter(
        "fn probe(pointer: &unsafe Record) -> Int { unsafe { (*pointer).third } }",
        false,
    );
    let mut slots = Box::new([1, 2, 3].map(Value::from_i64));
    let base = slots.as_mut_ptr() as usize;
    vm.state
        .cbgr_bridge_extents
        .insert(base, std::mem::size_of_val(slots.as_ref()));
    vm.state.cbgr_bridge_extents.remove(&base);
    let entry = vm
        .state
        .module
        .find_function_by_name("raw_fields.probe")
        .unwrap();
    let result = vm.execute_function_with_args(entry, &[Value::from_ptr(base as *mut u8)]);
    assert!(result.is_err(), "stale record read returned {result:?}");
}

#[test]
fn readonly_raw_field_reference_keeps_read_permission_without_write() {
    let mut vm = interpreter(
        "fn borrow(pointer: &unsafe Record) -> &Int { unsafe { &(*pointer).second } }
         fn read(field: &Int) -> Int { *field }
         fn write(field: &mut Int) { *field = 99; }",
        false,
    );
    let mut slots = Box::new([1, 73, 3].map(Value::from_i64));
    let base = slots.as_mut_ptr() as usize;
    vm.state
        .cbgr_bridge_extents
        .insert(base, std::mem::size_of_val(slots.as_ref()));
    let borrow = vm
        .state
        .module
        .find_function_by_name("raw_fields.borrow")
        .unwrap();
    let reference = vm
        .execute_function_with_args(borrow, &[Value::from_i64(base as i64)])
        .unwrap();
    let read = vm
        .state
        .module
        .find_function_by_name("raw_fields.read")
        .unwrap();
    assert_eq!(
        vm.execute_function_with_args(read, &[reference])
            .unwrap()
            .try_as_i64(),
        Some(73)
    );
    let write = vm
        .state
        .module
        .find_function_by_name("raw_fields.write")
        .unwrap();
    let rejected = vm.execute_function_with_args(write, &[reference]);
    assert!(
        matches!(
            rejected,
            Err(verum_vbc::interpreter::InterpreterError::CapabilityDenied { .. })
        ),
        "{rejected:?}"
    );
    assert_eq!(slots.map(|value| value.as_i64()), [1, 73, 3]);
    vm.state.cbgr_bridge_extents.remove(&base);
}

#[test]
fn shared_raw_field_references_coexist() {
    let mut vm = interpreter(
        "fn probe(pointer: &unsafe Record) -> Int {
             let first = unsafe { &(*pointer).first };
             let second = unsafe { &(*pointer).second };
             *first + *second
         }",
        false,
    );
    let mut slots = Box::new([31, 42, 3].map(Value::from_i64));
    let base = slots.as_mut_ptr() as usize;
    vm.state
        .cbgr_bridge_extents
        .insert(base, std::mem::size_of_val(slots.as_ref()));
    let probe = vm
        .state
        .module
        .find_function_by_name("raw_fields.probe")
        .unwrap();
    assert_eq!(
        vm.execute_function_with_args(probe, &[Value::from_i64(base as i64)])
            .unwrap()
            .try_as_i64(),
        Some(73)
    );
    vm.state.cbgr_bridge_extents.remove(&base);
}

#[test]
fn raw_field_references_expire_when_the_allocation_is_freed() {
    let mut vm = interpreter(
        "@intrinsic(\"cbgr_allocate\") unsafe fn allocate(size: Int, align: Int) -> Int;
         @intrinsic(\"cbgr_deallocate\") unsafe fn deallocate(address: Int);
         fn stale() -> &mut Int {
             let address = unsafe { allocate(Record.stride, Record.alignment) };
             let pointer = address as &unsafe mut Record;
             unsafe { (*pointer).second = 73; }
             let field = unsafe { &mut (*pointer).second };
             unsafe { deallocate(address); }
             field
         }
         fn read(field: &Int) -> Int { *field }
         fn write(field: &mut Int) { *field = 99; }",
        false,
    );
    let stale = vm
        .state
        .module
        .find_function_by_name("raw_fields.stale")
        .unwrap();
    let field = vm.execute_function(stale).unwrap();
    assert!(
        field.is_thin_ref(),
        "a field borrow must carry its revocable ticket"
    );
    assert!(vm.state.cbgr_bridge_extents.is_empty());
    for name in ["raw_fields.read", "raw_fields.write"] {
        let entry = vm.state.module.find_function_by_name(name).unwrap();
        let result = vm.execute_function_with_args(entry, &[field]);
        assert!(
            matches!(
                result,
                Err(verum_vbc::interpreter::InterpreterError::CbgrViolation {
                    kind: verum_vbc::interpreter::CbgrViolationKind::UseAfterFree,
                    ..
                })
            ),
            "{name}: stale raw field access returned {result:?}"
        );
    }
}

#[test]
fn raw_integer_words_follow_their_storage_through_source_and_wire() {
    use verum_vbc::deserialize::deserialize_module_validated;

    let source = r#"module pointer_words;
        type Pair is { before: Int, word: Int, after: Int };
        fn read_word(p: *const Int) -> Int { unsafe { *p } }
        fn write_word(p: *mut Int, value: Int) { unsafe { *p = value; } }
        fn increment(p: *mut UInt64) { unsafe { *p += 1_u64; } }
        fn managed(value: Int) -> Int {
            let mut item = Pair { before: -31, word: 0, after: 67 };
            let ptr = &mut item.word as *mut Int;
            write_word(ptr, value);
            if item.word != value || item.before != -31 || item.after != 67 { return 1; }
            read_word(ptr)
        }
        fn local(value: Int) -> Int {
            let mut item = 11;
            let ptr = &mut item as *mut Int;
            write_word(ptr, value);
            if item != value { return 2; }
            read_word(ptr)
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let restored = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, restored] {
        let [read, write, increment, managed, local] =
            ["read_word", "write_word", "increment", "managed", "local"]
                .map(|name| image.find_function_by_name(&format!("pointer_words.{name}")).unwrap());
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        for integer in [73, -317, 0x7ff9_0000_0000_0029, i64::MIN + 1] {
            let value = Value::from_i64(integer);
            let mut bytes = [0xa5; 16];
            bytes[3..11].copy_from_slice(&integer.to_ne_bytes());
            let raw = Value::from_ptr(bytes[3..].as_mut_ptr());
            assert_eq!(vm.execute_function_with_args(read, &[raw]).unwrap().try_as_i64(), Some(integer));
            bytes[3..11].fill(0);
            vm.execute_function_with_args(write, &[raw, value]).unwrap();
            assert_eq!(&bytes[3..11], &integer.to_ne_bytes());
            vm.execute_function_with_args(increment, &[raw]).unwrap();
            assert_eq!(&bytes[3..11], &integer.wrapping_add(1).to_ne_bytes());
            assert_eq!(bytes[..3], [0xa5; 3]);
            assert_eq!(bytes[11..], [0xa5; 5]);
            for entry in [managed, local] {
                assert_eq!(vm.execute_function_with_args(entry, &[value]).unwrap().try_as_i64(), Some(integer));
            }
        }
        // A slice carrier can identify packed integers or initialized Value slots.
        use verum_vbc::value::{Capabilities, FatRef};
        let payload = 0x7ff8_0000_0000_0031_i64;
        let mut bytes = payload.to_ne_bytes();
        let mut slice = FatRef::slice(bytes.as_mut_ptr(), 0, 0, Capabilities::READ_ONLY, 1);
        slice.reserved = 8;
        let readonly = Value::from_fat_ref(slice);
        assert_eq!(vm.execute_function_with_args(read, &[readonly]).unwrap().try_as_i64(), Some(payload));
        assert!(vm.execute_function_with_args(write, &[readonly, Value::from_i64(5)]).is_err());
        assert_eq!(bytes, payload.to_ne_bytes());
        slice.metadata = 0;
        assert!(vm.execute_function_with_args(read, &[Value::from_fat_ref(slice)]).is_err());
        slice.metadata = 1;
        slice.reserved = 0x88;
        assert!(vm.execute_function_with_args(read, &[Value::from_fat_ref(slice)]).is_err());
        let mut slot = Value::from_i64(13);
        let view = FatRef::slice(std::ptr::from_mut(&mut slot).cast(), 0, 0, Capabilities::MUT_EXCLUSIVE, 1);
        let address = Value::from_fat_ref(view);
        vm.execute_function_with_args(write, &[address, Value::from_i64(payload)]).unwrap();
        assert_eq!(slot.try_as_i64(), Some(payload));
        assert_eq!(vm.execute_function_with_args(read, &[address]).unwrap().try_as_i64(), Some(payload));
        assert!(vm.execute_function_with_args(read, &[Value::nil()]).is_err());
    }
}

#[path = "fixtures/raw_integer_word.rs"]
mod raw_integer_word;

#[test]
fn public_word_operations_preserve_all_bits_in_native_memory() {
    let source = raw_integer_word::module();
    let bytes = serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [source, wire] {
        let entry = module.find_function_by_name("core.intrinsics.tests.integer_words.main").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn raw_word_access_uses_the_exposed_inline_record_slot() {
    let mut vm = interpreter(
        "fn read(p: *const Int) -> Int { unsafe { *p } }
         fn write(p: *mut Int, n: Int) { unsafe { *p = n; } }
         fn probe(p: &unsafe mut Record, n: Int) -> Int {
             let field = unsafe { &mut (*p).second as *mut Int };
             let before = read(field);
             write(field, n);
             before
         }",
        false,
    );
    let [probe, read] = ["probe", "read"].map(|name| {
        vm.state
            .module
            .find_function_by_name(&format!("raw_fields.{name}"))
            .unwrap()
    });
    // The projected record is the second one in its allocation.
    let mut storage = [1, 2, 3, 4, 73, 6].map(Value::from_i64);
    let base = storage.as_mut_ptr() as usize;
    let bytes = std::mem::size_of_val(&storage);
    let stride = std::mem::size_of::<Value>();
    let word = Value::from_ptr((base + 4 * stride) as *mut u8);
    vm.state.cbgr_bridge_extents.insert(base, bytes);
    // A word that merely resembles a tagged Int is still a native word.
    let raw = vm.execute_function_with_args(read, &[word]).unwrap();
    assert_eq!(raw.try_as_i64(), Some(storage[4].bits() as i64));
    let interior = Value::from_ptr((base + 3 * stride) as *mut u8);
    let observed = vm
        .execute_function_with_args(probe, &[interior, Value::from_i64(-317)])
        .unwrap();
    assert_eq!(observed.try_as_i64(), Some(73));
    assert_eq!(storage.map(|v| v.as_i64()), [1, 2, 3, 4, -317, 6]);
    assert_eq!(
        vm.execute_function_with_args(read, &[word])
            .unwrap()
            .try_as_i64(),
        Some(-317)
    );
    vm.state.cbgr_bridge_extents.remove(&base);
}

#[test]
fn an_inline_foreign_record_address_never_becomes_a_boxed_value_slot() {
    // The alignment of the array and its initially zero first word match
    // raw, zero-filled segment storage before any entry has been initialized.
    #[repr(C)]
    struct Page {
        guard: u64,
        rows: [[u8; 8]; 2],
        tail: u64,
    }
    let source = r#"
        @repr(C, packed) type Row is { state: Byte, count: Byte, padding: [Byte; 6] };
        @repr(C) type Page is { guard: UInt64, rows: [Row; 2], tail: UInt64 };
        fn initialize(page: *mut Page) -> Int {
            unsafe {
                let row: *mut Row = (&mut (*page).rows) as *mut Row;
                (*row).state = 2_u8;
                (*row).count = 73_u8;
                (*row).count as Int
            }
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let restored = verum_vbc::deserialize::deserialize_module_validated(
        &serialize_module(&module).unwrap(),
    ).unwrap();
    for image in [module, restored] {
        let entry = image.find_function_by_name("initialize").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let mut page = Page { guard: 37, rows: [[0; 8], [0xcc; 8]], tail: 41 };
        let ptr = Value::from_ptr(&raw mut page);
        for _ in 0..2 {
            let result = vm.execute_function_with_args(entry, &[ptr]).unwrap();
            assert_eq!(result.try_as_i64(), Some(73));
            assert_eq!(page.rows[0], [2, 73, 0, 0, 0, 0, 0, 0]);
            assert_eq!(page.rows[1], [0xcc; 8]);
            assert_eq!((page.guard, page.tail), (37, 41));
        }
        let error = vm.execute_function_with_args(entry, &[Value::unit()]).unwrap_err();
        assert!(error.to_string().contains("receiver register"), "{error:?}");
    }
}
