//! Declared generic pointer operations retain their telescope through source and wire.
#![cfg(feature = "codegen")]

use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, TypeId, TypeRef, VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    instruction::{LayoutProperty, MemSubOpcode},
    interpreter::Interpreter,
    types::{CbgrTier, TypeParamId},
};

fn compile(source: &str, unit: bool) -> VbcModule {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("pointer_layout"));
    if unit {
        compiler.collect_unit_declarations(&[&ast]).unwrap();
        compiler.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap();
        compiler.finalize_module_from_state().unwrap()
    } else {
        compiler.compile_module(&ast).unwrap()
    }
}
fn variants(module: VbcModule) -> [VbcModule; 2] {
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    ).unwrap();
    [module, wire]
}

#[test]
fn volatile_formals_retain_their_pointee_while_using_the_pointer_abi() {
    use verum_vbc::types::Mutability;
    let source = "
        fn choose<T>(read: *volatile T, write: *volatile mut T) -> *volatile T { read }
    ";
    for unit in [false, true] {
        for module in variants(compile(source, unit)) {
            verum_vbc::validate::validate_module(&module).unwrap();
            let function = module.get_function(module.find_function_by_name("pointer_layout.choose").unwrap()).unwrap();
            let formals = function.semantic_parameter_types().unwrap();
            for (index, permission) in [Mutability::Immutable, Mutability::Mutable].into_iter().enumerate() {
                let expected = TypeRef::Reference {
                    inner: Box::new(TypeRef::Generic(TypeParamId(0))),
                    mutability: permission,
                    tier: CbgrTier::Tier2,
                };
                assert_eq!(formals[index], Some(expected));
                assert_eq!(function.params[index].type_ref, TypeRef::Concrete(TypeId::PTR));
            }
        }
    }
}

#[test]
fn volatile_scalars_access_only_the_declared_bytes_and_preserve_the_language_value() {
    use verum_vbc::Value;
    let source = r#"
        @intrinsic("volatile_load_acquire")
        fn load<T>(pointer: *volatile T) -> T;
        @intrinsic("volatile_store_release")
        fn store<T>(pointer: *volatile mut T, value: T);
        type Short is Int16;
        fn exchange<T>(pointer: *volatile mut T, value: T) -> T {
            store<T>(pointer, value);
            load<T>(pointer as *volatile T)
        }
        fn byte(pointer: *volatile mut Byte, value: Byte) -> Byte { exchange<Byte>(pointer, value) }
        fn short(pointer: *volatile mut Short, value: Short) -> Short { exchange<Short>(pointer, value) }
        fn unsigned_word(pointer: *volatile mut UInt32, value: UInt32) -> UInt32 { exchange<UInt32>(pointer, value) }
        fn single(pointer: *volatile mut Float32, value: Float32) -> Float32 { exchange<Float32>(pointer, value) }
        fn double_value(pointer: *volatile mut Float64, value: Float64) -> Float64 { exchange<Float64>(pointer, value) }
        fn flag(pointer: *volatile mut Bool, value: Bool) -> Bool { exchange<Bool>(pointer, value) }
        fn letter(pointer: *volatile mut Char, value: Char) -> Char { exchange<Char>(pointer, value) }
    "#;
    #[repr(align(8))]
    struct Guarded([u8; 24]);
    for unit in [false, true] {
        for module in variants(compile(source, unit)) {
            verum_vbc::validate::validate_module(&module).unwrap();
            let mut vm = Interpreter::new(module.clone().into());
            let cases: &[(&str, Value, &[u8])] = &[
                ("byte", Value::from_i64(213), &[213]),
                ("short", Value::from_i64(-1234), &(-1234_i16).to_ne_bytes()),
                ("unsigned_word", Value::from_i64(0xf2345678), &0xf2345678_u32.to_ne_bytes()),
                ("single", Value::from_f64(-17.25), &(-17.25_f32).to_ne_bytes()),
                ("double_value", Value::from_f64(103.125), &103.125_f64.to_ne_bytes()),
                ("flag", Value::from_bool(true), &[1]),
                ("letter", Value::from_char('λ'), &u32::from('λ').to_ne_bytes()),
            ];
            for &(name, value, bytes) in cases {
                let entry = module.find_function_by_name(&format!("pointer_layout.{name}")).unwrap();
                let mut memory = Guarded([0xa5; 24]);
                let pointer = Value::from_ptr(memory.0[8..].as_mut_ptr());
                let result = vm.execute_function_with_args(entry, &[pointer, value]).unwrap();
                assert_eq!(result, value, "{name}");
                let mut expected = [0xa5; 24];
                expected[8..8 + bytes.len()].copy_from_slice(bytes);
                assert_eq!(memory.0, expected, "{name}");
            }
        }
    }
}

#[test]
fn plain_and_ordered_mmio_use_volatile_memory_instructions_at_the_source_width() {
    use verum_vbc::instruction::MemoryOrdering;
    let source = r#"
        fn fetch(p: *volatile UInt32) -> UInt32 { @intrinsic("volatile_load", p) }
        fn put(p: *volatile mut UInt32, n: UInt32) { @intrinsic("volatile_store", p, n); }
        fn acquire(p: *volatile UInt32) -> UInt32 { @intrinsic("volatile_load_acquire", p) }
        fn release(p: *volatile mut UInt32, n: UInt32) { @intrinsic("volatile_store_release", p, n); }
    "#;
    let read = MemSubOpcode::PtrReadVolatile.to_byte();
    let write = MemSubOpcode::PtrWriteVolatile.to_byte();
    for unit in [false, true] {
        for module in variants(compile(source, unit)) {
            for (name, expected) in [
                ("fetch", vec![(false, read)]), ("put", vec![(false, write)]),
                ("acquire", vec![(false, read), (true, MemoryOrdering::Acquire as u8)]),
                ("release", vec![(true, MemoryOrdering::Release as u8), (false, write)]),
            ] {
                let f = module.get_function(module.find_function_by_name(&format!("pointer_layout.{name}")).unwrap()).unwrap();
                let start = f.bytecode_offset as usize;
                let body = verum_vbc::bytecode::decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize]).unwrap();
                let ops: List<_> = body.iter().filter_map(|instruction| match instruction {
                    Instruction::MemExtended { sub_op, operands } if *sub_op == read || *sub_op == write => {
                        assert_eq!(operands.last(), Some(&4), "{name}");
                        Some((false, *sub_op))
                    }
                    Instruction::AtomicFence { ordering } => Some((true, *ordering)),
                    _ => None,
                }).collect();
                assert_eq!(ops.as_slice(), expected.as_slice(), "{name}");
            }
        }
    }
}

#[test]
fn volatile_addresses_alias_the_original_scalar_across_calls_and_reborrows() {
    let program = include_str!("fixtures/volatile_local_storage.vr");
    for unit in [false, true] {
        for module in variants(compile(program, unit)) {
            verum_vbc::validate::validate_module(&module).unwrap();
            let entry = module.find_function_by_name("pointer_layout.probe").unwrap();
            let value = Interpreter::new(module.into()).execute_function(entry).unwrap();
            assert_eq!(value.try_as_i64(), Some(73), "unit={unit}");
        }
    }
}

#[test]
fn addressable_scalars_require_their_wire_revision() {
    let previous = verum_vbc::format::RAW_SCALAR_PLACE_VERSION - 1;
    let load_previous = |source| {
        let module = compile(source, true);
        let mut bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        bytes[6..8].copy_from_slice(&previous.to_le_bytes());
        verum_vbc::deserialize::deserialize_module_validated(&bytes)
    };
    let borrowed = "
        fn read(value: &Int16) -> Int16 { *value }
        fn probe() -> Int {
            let value: Int16 = -713 as Int16;
            read(&value) as Int
        }
    ";
    let error = load_previous(borrowed).unwrap_err();
    assert!(error.to_string().contains("scalar local storage declaration requires VBC 2.86"), "{error}");

    let module = load_previous("fn probe() -> Int { (-713 as Int16) as Int }").unwrap();
    let entry = module.find_function_by_name("pointer_layout.probe").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(-713));
}

#[test]
fn shared_local_storage_retains_its_write_restriction_after_a_raw_cast() {
    let program = include_str!("fixtures/volatile_readonly_local.vr");
    for unit in [false, true] {
        for module in variants(compile(program, unit)) {
            let entry = module.find_function_by_name("pointer_layout.probe").unwrap();
            let error = Interpreter::new(module.into()).execute_function(entry).unwrap_err();
            use verum_vbc::value::Capabilities;
            assert!(matches!(error,
                verum_vbc::interpreter::InterpreterError::CapabilityDenied { required, actual }
                    if required == u64::from(Capabilities::WRITE)
                    && actual == u64::from(Capabilities::READ_ONLY.0)
            ), "{error:?}");
        }
    }
}

#[test]
fn volatile_reinterpretation_respects_the_exposed_local_extent() {
    let program = r#"
        fn byte() -> Byte {
            let value: UInt32 = 0x01020304_u32;
            let word = &checked value as *volatile UInt32;
            let narrow = word as *volatile Byte;
            @intrinsic("volatile_load", narrow)
        }
        fn wide() -> UInt32 {
            let value: Byte = 19_u8;
            let byte = &value as *volatile Byte;
            let wide = byte as *volatile UInt32;
            @intrinsic("volatile_load", wide)
        }
    "#;
    for unit in [false, true] {
        for module in variants(compile(program, unit)) {
            let byte = module.find_function_by_name("pointer_layout.byte").unwrap();
            let wide = module.find_function_by_name("pointer_layout.wide").unwrap();
            let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
            let value = vm.execute_function(byte).unwrap();
            assert_eq!(value.try_as_i64(), Some(i64::from(0x01020304_u32.to_ne_bytes()[0])));
            let error = vm.execute_function(wide).unwrap_err();
            assert!(matches!(error, verum_vbc::interpreter::InterpreterError::InvalidOperand {
                ref message
            } if message.contains("exceeds the exposed scalar")), "{error:?}");
        }
    }
}

#[test]
fn misaligned_volatile_scalar_access_fails_before_touching_native_bytes() {
    let program = r#"
        fn fetch(p: *volatile UInt32) -> UInt32 { @intrinsic("volatile_load", p) }
        fn put(p: *volatile mut UInt32) { @intrinsic("volatile_store", p, 73_u32); }
    "#;
    for module in variants(compile(program, true)) {
        let mut words = [0x01020304_u32, 0x05060708];
        let address = verum_vbc::Value::from_ptr(words.as_mut_ptr().cast::<u8>().wrapping_add(1));
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        for name in ["pointer_layout.fetch", "pointer_layout.put"] {
            let entry = vm.state.module.find_function_by_name(name).unwrap();
            let error = vm.execute_function_with_args(entry, &[address]).unwrap_err();
            assert!(matches!(error, verum_vbc::interpreter::InterpreterError::InvalidOperand {
                ref message
            } if message.contains("alignment")), "{error:?}");
            assert_eq!(words, [0x01020304, 0x05060708]);
        }
    }
}

#[test]
fn generic_raw_pointee_and_integer_offset_survive_both_publication_paths() {
    for unit in [false, true] {
        for module in variants(compile(r#"
            fn advance<T>(pointer: *const T, count: ISize) -> *const T {
                @intrinsic("ptr_offset", pointer, count)
            }
            fn identity<T>(value: T) -> T { value }
            fn ordinary(value: Int) -> Int { value }
        "#, unit)) {
            verum_vbc::validate::validate_module(&module).unwrap();
            let selected = module.find_function_by_name("pointer_layout.advance").unwrap();
            let descriptor = module.get_function(selected).unwrap();
            assert!(descriptor.is_generic, "published telescope must control generic code");
            assert_eq!(descriptor.type_params.len(), 1);
            let parameters = descriptor.semantic_parameter_types().unwrap();
            assert!(matches!(&parameters[0], Some(TypeRef::Reference { inner, tier: CbgrTier::Tier2, .. })
                if **inner == TypeRef::Generic(TypeParamId(0))));
            assert_eq!(parameters[1], Some(TypeRef::Concrete(TypeId::INT)));
            let start = descriptor.bytecode_offset as usize;
            let body = verum_vbc::bytecode::decode_instructions(
                &module.bytecode[start..start + descriptor.bytecode_length as usize],
            ).unwrap();
            assert!(body.iter().any(|instruction| matches!(instruction,
                Instruction::TypeLayout { type_ref: TypeRef::Generic(TypeParamId(0)), property: LayoutProperty::Stride, .. })));
            assert!(body.iter().any(|instruction| matches!(instruction,
                Instruction::MemExtended { sub_op, operands } if *sub_op == MemSubOpcode::PtrAddT as u8 && operands.last() == Some(&1))));
            for (name, generic) in [("pointer_layout.identity", true), ("pointer_layout.ordinary", false)] {
                assert_eq!(module.get_function(module.find_function_by_name(name).unwrap()).unwrap().is_generic, generic);
            }
        }
    }
}

#[test]
fn declared_widths_and_negative_offsets_execute_without_wrapper_name_dispatch() {
    for unit in [false, true] {
        for module in variants(compile(r#"
            fn advance<T>(pointer: *const T, count: ISize) -> *const T {
                @intrinsic("ptr_offset", pointer, count)
            }
            fn retreat<T>(pointer: *const T, count: ISize) -> *const T {
                @intrinsic("ptr_sub", pointer, count)
            }
            fn ptr_offset(pointer: *const Byte, count: Int) -> Int { 73 }
            fn probe() -> Int {
                let a = advance<Byte>(4096 as *const Byte, 3) as Int;
                let b = advance<UInt32>(4096 as *const UInt32, 3) as Int;
                let c = advance<Int128>(4096 as *const Int128, 3) as Int;
                let d = advance<Byte>(4096 as *const Byte, -3) as Int;
                let e = retreat<UInt32>(4096 as *const UInt32, 3) as Int;
                if a == 4099 && b == 4108 && c == 4144 && d == 4093 && e == 4084 {
                    ptr_offset(4096 as *const Byte, 3)
                } else { 0 }
            }
        "#, unit)) {
            verum_vbc::validate::validate_module(&module).unwrap();
            let entry = module.find_function_by_name("pointer_layout.probe").unwrap();
            let value = Interpreter::new(module.into()).execute_function(entry).unwrap();
            assert_eq!(value.try_as_i64(), Some(73), "unit={unit}");
        }
    }
}

#[test]
fn raw_pointer_arithmetic_refuses_missing_pointee_authority() {
    for source in [
        "fn invalid(pointer: Int, count: Int) -> Int { @intrinsic(\"ptr_offset\", pointer, count) }",
        "fn invalid(pointer: *const Unbound, count: Int) -> Int { @intrinsic(\"ptr_offset\", pointer, count) }",
    ] {
        let ast = Parser::new(source).parse_module().unwrap();
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("pointer_layout"));
        assert!(compiler.compile_module(&ast).is_err());
    }
    // A declared user type remains nominal instead of acquiring a scalar layout
    // from a familiar name. Its pointer arithmetic carries that exact owner.
    let module = compile("type Byte is { first: Int, second: Int }; fn advance(pointer: *const Byte, count: Int) -> *const Byte { @intrinsic(\"ptr_offset\", pointer, count) }", false);
    let body = module.get_function(module.find_function_by_name("pointer_layout.advance").unwrap()).unwrap().instructions.as_ref().unwrap();
    let owners: List<_> = body.iter().filter_map(|instruction| match instruction {
        Instruction::TypeLayout { type_ref, property: LayoutProperty::Stride, .. } => Some(type_ref), _ => None,
    }).collect();
    assert_eq!(owners.len(), 1);
    assert_ne!(owners[0], &TypeRef::Concrete(TypeId::U8));
}

fn volatile_block_source() -> verum_common::Text {
    let source = include_str!("../../../core/intrinsics/memory.vr");
    let mut program = verum_common::Text::new();
    for marker in [r#"@intrinsic("volatile_copy")"#, r#"@intrinsic("volatile_set")"#] {
        let start = source.find(marker).unwrap();
        let end = start + source[start..].find(';').unwrap();
        program.push_str(&source[start..=end]);
        program.push_str("\n");
    }
    program.push_str(r#"
        fn words(src: *const UInt16, dst: *mut UInt16, n: USize) {
            unsafe { volatile_copy<UInt16>(src, dst, n); }
        }
        fn fill(dst: *mut UInt16, x: UInt16, n: USize) {
            unsafe { volatile_set<UInt16>(dst, x, n); }
        }
        fn floats(dst: *mut Float32, x: Float32, n: USize) {
            unsafe { volatile_set<Float32>(dst, x, n); }
        }
        fn bits(src: *const Float64, dst: *mut Float64, n: USize) {
            unsafe { volatile_copy<Float64>(src, dst, n); }
        }
    "#);
    program
}

#[test]
fn volatile_blocks_preserve_element_width_bits_and_both_overlap_directions() {
    use verum_vbc::Value;
    let source = volatile_block_source();
    for unit in [false, true] {
        for module in variants(compile(source.as_str(), unit)) {
            let entry = |name| module.find_function_by_name(&format!("pointer_layout.{name}")).unwrap();
            let mut vm = Interpreter::try_new_validated(module.clone().into()).unwrap();
            let integer = Value::from_i64;
            let null = integer(0);
            vm.execute_function_with_args(entry("words"), &[null, null, integer(0)]).unwrap();
            vm.execute_function_with_args(entry("fill"), &[null, integer(1), integer(0)]).unwrap();

            let mut data = [1_u16, 2, 3, 4, 5, 6];
            let base = data.as_mut_ptr();
            let ptr = |i| Value::from_ptr(base.wrapping_add(i));
            vm.execute_function_with_args(entry("words"), &[ptr(1), ptr(1), integer(3)]).unwrap();
            assert_eq!(data, [1, 2, 3, 4, 5, 6]);
            vm.execute_function_with_args(entry("words"), &[ptr(1), ptr(2), integer(3)]).unwrap();
            assert_eq!(data, [1, 2, 2, 3, 4, 6]);
            vm.execute_function_with_args(entry("words"), &[ptr(2), ptr(1), integer(3)]).unwrap();
            assert_eq!(data, [1, 2, 3, 4, 4, 6]);
            vm.execute_function_with_args(entry("fill"), &[ptr(1), integer(0x1234), integer(3)]).unwrap();
            assert_eq!(data, [1, 0x1234, 0x1234, 0x1234, 4, 6]);

            let mut floats = [0_f32; 4];
            vm.execute_function_with_args(entry("floats"), &[
                Value::from_ptr(floats.as_mut_ptr().wrapping_add(1)), Value::from_f64(-17.25), integer(2),
            ]).unwrap();
            assert_eq!(floats, [0.0, -17.25, -17.25, 0.0]);
            let mut raw = [0x7ff8_1234_5678_90ab_u64, 0, 3];
            let start = raw.as_mut_ptr();
            vm.execute_function_with_args(entry("bits"), &[
                Value::from_ptr(start), Value::from_ptr(start.wrapping_add(1)), integer(1),
            ]).unwrap();
            assert_eq!(raw, [0x7ff8_1234_5678_90ab_u64, 0x7ff8_1234_5678_90ab_u64, 3]);
        }
    }
}

#[test]
fn volatile_blocks_validate_the_complete_transfer_before_writing() {
    use verum_vbc::Value;
    let module = compile(volatile_block_source().as_str(), true);
    let mut data = [0x1234_u16, 0x5678, 0x9abc, 0xdef0];
    let base = data.as_mut_ptr();
    let pointer = Value::from_ptr(base);
    let short = Value::from_ptr(base.wrapping_add(2));
    let unaligned = Value::from_ptr(base.cast::<u8>().wrapping_add(1));
    let n = Value::from_i64;
    for (name, args, expected) in [
        ("words", [pointer, short, n(2)], "exceeds live storage"),
        ("words", [short, pointer, n(2)], "exceeds live storage"),
        ("fill", [short, n(55), n(2)], "exceeds live storage"),
        ("fill", [Value::from_ptr(base.wrapping_add(3)), n(55), n(1)], "exceeds live storage"),
        ("fill", [unaligned, n(55), n(1)], "misaligned"),
        ("fill", [pointer, n(55), n(i64::MAX)], "size overflow"),
        ("fill", [pointer, n(55), n(-1)], "element count"),
        ("fill", [n(-2), n(55), n(1)], "address overflow"),
    ] {
        let mut vm = Interpreter::new(module.clone().into());
        // Only the first three words are live. The final canary is physically
        // present so the negative test cannot write outside this Rust array.
        vm.state.cbgr_bridge_extents.insert(base.addr(), 6);
        let entry = module.find_function_by_name(&format!("pointer_layout.{name}")).unwrap();
        let err = vm.execute_function_with_args(entry, &args).unwrap_err();
        vm.state.cbgr_bridge_extents.remove(&base.addr());
        assert!(err.to_string().contains(expected), "{err:?}");
        assert_eq!(data, [0x1234, 0x5678, 0x9abc, 0xdef0]);
    }
}

#[test]
fn volatile_blocks_reject_incompatible_declarations_before_execution() {
    let mut declared = volatile_block_source();
    declared.push_str("fn owned(p: *mut Text, v: Text, n: USize) { unsafe { volatile_set<Text>(p, v, n); } }");
    for (source, reason) in [
        (declared.as_str(), "native scalar"),
        (r#"fn bad(p: *mut Text, v: Text, n: USize) { unsafe { @intrinsic("volatile_set", p, v, n); } }"#, "native scalar"),
        (r#"fn bad(p: *const UInt128, q: *mut UInt128, n: USize) { unsafe { @intrinsic("volatile_copy", p, q, n); } }"#, "native scalar"),
        (r#"fn bad(p: *const Int32, q: *mut UInt32, n: USize) { unsafe { @intrinsic("volatile_copy", p, q, n); } }"#, "element types"),
        (r#"fn bad(p: *const UInt16, q: *const UInt16, n: USize) { unsafe { @intrinsic("volatile_copy", p, q, n); } }"#, "mutable raw destination"),
        (r#"fn bad(p: *mut UInt16, x: Int16, n: USize) { unsafe { @intrinsic("volatile_set", p, x, n); } }"#, "element types"),
        (r#"fn bad(p: *mut Byte, x: Byte, n: Int) { unsafe { @intrinsic("volatile_set", p, x, n); } }"#, "count must be USize"),
        (r#"fn bad(p: *mut Byte, x: Byte, n: USize) { @intrinsic("volatile_set", p, x, n); }"#, "requires unsafe"),
    ] {
        let ast = Parser::new(source).parse_module().unwrap();
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("negative").with_strict_codegen());
        let err = compiler.compile_module(&ast).unwrap_err();
        assert!(err.to_string().contains(reason), "{source}: {err:?}");
    }
}
