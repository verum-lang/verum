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
