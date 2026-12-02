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
