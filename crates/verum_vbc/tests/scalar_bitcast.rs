//! Exercise unsafe source declarations, generic frame substitution, archive
//! transport and the independent IEEE-width convenience operations.
#![cfg(feature = "codegen")]
use verum_common::Shared;
use verum_fast_parser::Parser;
use verum_vbc::{
    ArchiveBuilder, FunctionId, Instruction, Value, VbcModule,
    bytecode::{decode_instruction, decode_instructions, encode_instruction},
    bytecode_remap::{IdRemap, rewrite_instruction_ids},
    codegen::{CodegenConfig, CodegenError, VbcCodegen},
    instruction::Reg,
    interpreter::{Interpreter, InterpreterError},
    module::FunctionDescriptor,
    types::{TypeId, TypeParamId, TypeRef},
};

fn compile(source: &str) -> Result<VbcModule, CodegenError> {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut config = CodegenConfig::new("probe");
    config.strict_codegen = true;
    VbcCodegen::with_config(config).compile_module(&ast)
}

fn reopen(module: &VbcModule) -> Result<VbcModule, verum_vbc::error::VbcError> {
    let mut builder = ArchiveBuilder::new().with_compression();
    builder.add_module(&module.name, module, &[])?;
    builder.finish().load_module_by_index(0)
}

fn run(module: &VbcModule, name: &str, value: Value) -> Result<Value, InterpreterError> {
    let entry = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name).and_then(|n| n.rsplit('.').next()) == Some(name))
        .unwrap()
        .id;
    Interpreter::new(Shared::new(module.clone()).into_arc())
        .execute_function_with_args(entry, &[value])
}

#[test]
fn standard_library_declaration_is_executable_before_and_after_publication() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../core/intrinsics/conversion.vr"
    ));
    let mut ast = Parser::new(source).parse_module().unwrap();
    ast.items.retain(|item| {
        matches!(&item.kind,verum_ast::ItemKind::Function(f)
        if f.name.name.as_str()=="bitcast")
    });
    assert_eq!(ast.items.len(), 1);
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.intrinsics.conversion"));
    cg.register_stdlib_intrinsics();
    cg.collect_unit_declarations(&[&ast]).unwrap();
    cg.resolve_pending_imports();
    cg.compile_items_into_state(&ast).unwrap();
    let module = cg.finalize_module_from_state().unwrap();
    for m in [&module, &reopen(&module).unwrap()] {
        let f = m
            .functions
            .iter()
            .find(|f| m.get_string(f.name).and_then(|n| n.rsplit('.').next()) == Some("bitcast"))
            .unwrap();
        assert_eq!(f.type_params.len(), 2);
        let start = f.bytecode_offset as usize;
        let body =
            decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize]).unwrap();
        assert!(!body.iter().any(|op| matches!(
            op,
            Instruction::Panic { .. }
                | Instruction::PanicValue { .. }
                | Instruction::PanicAt { .. }
        )));
        assert_eq!(
            body.iter()
                .filter(|op| matches!(op, Instruction::ScalarBitcast {
            source: TypeRef::Generic(a), target: TypeRef::Generic(b), ..
        } if *a==f.type_params[0].id && *b==f.type_params[1].id))
                .count(),
            1,
            "{body:?}"
        );
    }
}

const SOURCE: &str = r#"
    public unsafe fn bitcast<S, D>(x: S) -> D { @intrinsic("bitcast", x) }
    unsafe fn forward<A, B>(v: A) -> B { bitcast<A, B>(v) }
    unsafe fn float64_bits(x: UInt64) -> UInt64 {
        let v: Float64 = forward<UInt64, Float64>(x);
        forward<Float64, UInt64>(v)
    }
    unsafe fn float32_bits(x: UInt32) -> UInt32 {
        let v: Float32 = forward<UInt32, Float32>(x);
        forward<Float32, UInt32>(v)
    }
    fn typed32(x: UInt32) -> UInt32 {
        let v: Float32 = @intrinsic("f32_from_bits", x);
        @intrinsic("f32_to_bits", v)
    }
    unsafe fn signed_byte(v: UInt8) -> Int8 { bitcast<UInt8, Int8>(v) }
    unsafe fn unsigned_half(v: Int16) -> UInt16 { bitcast<Int16, UInt16>(v) }
    unsafe fn wide(v: UInt128) -> Int128 { bitcast<UInt128, Int128>(v) }
    unsafe fn unequal(v: Int16) -> Int32 { forward<Int16, Int32>(v) }
"#;

#[test]
fn actual_generic_bitcast_has_two_independent_witnesses_and_no_placeholder() {
    let m = compile(SOURCE).unwrap();
    for module in [&m, &reopen(&m).unwrap()] {
        let instructions = decode_instructions(&module.bytecode).unwrap();
        assert!(
            instructions
                .iter()
                .any(|op| matches!(op, Instruction::ScalarBitcast {
            source: TypeRef::Generic(a), target: TypeRef::Generic(b), ..
        } if a != b))
        );
        assert!(
            !instructions
                .iter()
                .any(|op| matches!(op, Instruction::Panic { .. }))
        );
        assert_eq!(
            run(module, "signed_byte", Value::from_i64(255))
                .unwrap()
                .try_as_i64(),
            Some(-1)
        );
        assert_eq!(
            run(module, "unsigned_half", Value::from_i64(-2))
                .unwrap()
                .try_as_i64(),
            Some(65534)
        );
        let high = (1_u128 << 127) | 91;
        let wide = run(module, "wide", Value::from_u128(high)).unwrap();
        assert_eq!(wide.as_i128_raw(), high);
        let err = run(module, "unequal", Value::from_i64(1)).unwrap_err();
        assert!(err.to_string().contains("equal scalar widths"), "{err}");
    }
}

#[test]
fn floating_transport_keeps_sign_payload_and_signalling_bits() {
    let m = compile(SOURCE).unwrap();
    for module in [&m, &reopen(&m).unwrap()] {
        for bits in [
            0_u64,
            1,
            1 << 63,
            0x7ff0_0000_0000_0000,
            0x7ff0_0000_0000_0021,
            0xfff0_0000_0000_0021,
            0x7ff8_0123_0045_0067,
            0xfff8_0000_0000_0021,
        ] {
            let got = run(module, "float64_bits", Value::from_i64(bits as i64)).unwrap();
            assert_eq!(got.try_as_i64(), Some(bits as i64), "{bits:#018x}");
        }
        let collision = Value::from_i64(0x7ff9_0000_0000_0042);
        assert!(matches!(
            run(module, "float64_bits", collision),
            Err(InterpreterError::UnsupportedRuntimeOperation { .. })
        ));
        for bits in [
            0_u32,
            1,
            1 << 31,
            0x3f80_0000,
            0x7f80_0000,
            0xff80_0000,
            0x7f80_0001,
            0xff80_0001,
            0x7fbf_ffff,
            0x7fc1_2345,
            0x7fff_ffff,
            0xffef_1234,
        ] {
            for name in ["float32_bits", "typed32"] {
                let got = run(module, name, Value::from_i64(i64::from(bits))).unwrap();
                assert_eq!(
                    got.try_as_i64(),
                    Some(i64::from(bits)),
                    "{name}: {bits:#010x}"
                );
            }
        }
    }
}

#[test]
fn concrete_width_and_non_numeric_declarations_are_refused_at_emission() {
    for source in [
        r#"fn bad(x: Int16) -> Float32 { @intrinsic("bitcast", x) }"#,
        r#"fn bad(x: Float64) -> UInt32 { @intrinsic("bitcast", x) }"#,
        r#"fn bad(x: &Int) -> Int { @intrinsic("bitcast", x) }"#,
        r#"fn bad(x: Int) -> Text { @intrinsic("bitcast", x) }"#,
        r#"type Token is { bits: Int }; fn bad(x: Token) -> Float { @intrinsic("bitcast", x) }"#,
    ] {
        let e = compile(source).unwrap_err().to_string();
        assert!(
            e.contains("equal scalar widths") || e.contains("declared numeric scalars"),
            "{source}: {e}"
        );
    }
}

fn program(source: TypeRef, target: TypeRef) -> VbcModule {
    let mut module = VbcModule::new("probe".into());
    let mut f = FunctionDescriptor::new(module.intern_string("probe"));
    for instruction in [
        Instruction::LoadSmallI {
            dst: Reg(128),
            value: -1,
        },
        Instruction::ScalarBitcast {
            dst: Reg(129),
            src: Reg(128),
            source,
            target,
        },
        Instruction::Ret { value: Reg(129) },
    ] {
        encode_instruction(&instruction, &mut module.bytecode);
    }
    f.bytecode_length = module.bytecode.len() as u32;
    f.register_count = 130;
    module.add_function(f);
    module
}

#[test]
fn wire_rejects_legacy_truncated_unbound_and_wrong_carriers() {
    let mut valid = program(TypeRef::Concrete(TypeId::I8), TypeRef::Concrete(TypeId::U8));
    let vm = reopen(&valid).unwrap();
    let value = Interpreter::new(Shared::new(vm).into_arc())
        .execute_function(FunctionId(0))
        .unwrap();
    assert_eq!(value.try_as_i64(), Some(255));
    valid.header.version_minor = verum_vbc::format::SCALAR_BITCAST_VERSION - 1;
    assert!(verum_vbc::validate::validate_module(&valid).is_err());
    let mut pos = 0;
    decode_instruction(&valid.bytecode, &mut pos).unwrap();
    let start = pos;
    decode_instruction(&valid.bytecode, &mut pos).unwrap();
    for end in start..pos {
        assert!(decode_instruction(&valid.bytecode[start..end], &mut 0).is_err());
    }
    for target in [
        TypeRef::Concrete(TypeId::I16),
        TypeRef::Concrete(TypeId::PTR),
        TypeRef::Generic(TypeParamId(0)),
    ] {
        assert!(reopen(&program(TypeRef::Concrete(TypeId::I8), target)).is_err());
    }
    let invalid = program(
        TypeRef::Concrete(TypeId::F64),
        TypeRef::Concrete(TypeId::I64),
    );
    let error = Interpreter::new(Shared::new(invalid).into_arc())
        .execute_function(FunctionId(0))
        .unwrap_err();
    assert!(
        error.to_string().contains("source does not match"),
        "{error}"
    );
}

#[test]
fn remap_rewrites_each_alias_identity_once() {
    struct Shift;
    impl IdRemap for Shift {
        fn map_type_id(&self, id: TypeId) -> TypeId {
            TypeId(id.0 + 100)
        }
    }
    let mut op = Instruction::ScalarBitcast {
        dst: Reg(1),
        src: Reg(0),
        source: TypeRef::Concrete(TypeId(8100)),
        target: TypeRef::Concrete(TypeId(8200)),
    };
    rewrite_instruction_ids(&mut op, &Shift);
    assert!(matches!(
        op,
        Instruction::ScalarBitcast {
            source: TypeRef::Concrete(TypeId(8200)),
            target: TypeRef::Concrete(TypeId(8300)),
            ..
        }
    ));
}

#[test]
fn fixed_ieee_declarations_cannot_change_registered_widths() {
    for source in [
        r#"@intrinsic("f64_from_bits") fn other(x: UInt32) -> Float;"#,
        r#"@intrinsic("f32_from_bits") fn other(x: UInt32) -> Float;"#,
        r#"@intrinsic("f32_to_bits") fn other(x: Float32) -> UInt64;"#,
        r#"@intrinsic("f64_to_bits") fn other(x: Float32) -> UInt64;"#,
    ] {
        assert!(compile(source).is_err(), "accepted {source}");
    }
    let module = compile(
        r#"
        @intrinsic("f64_from_bits") fn decode(x: UInt64) -> Float;
        @intrinsic("f64_to_bits") fn encode(x: Float) -> UInt64;
        fn exact(x: UInt64) -> UInt64 { encode(decode(x)) }
    "#,
    )
    .unwrap();
    let reopened = reopen(&module).unwrap();
    for bits in [0_i64, i64::MIN, 0x7ff0_0000_0000_0001_i64] {
        let result = run(&reopened, "exact", Value::from_i64(bits)).unwrap();
        assert_eq!(result.try_as_i64(), Some(bits));
    }
}

// These tests exercise the VM boundary directly. Source-level checks reject
// mismatched scalar representations before lowering, but loaded bytecode and
// host calls must never turn a borrowed operand into the numeric value zero.
#[test]
fn fixed_ieee_requires_scalar_registers_in_memory_and_in_archives() {
    let module = compile(
        r#"
        fn pack32(x: Float32) -> UInt32 { @intrinsic("f32_to_bits", x) }
        fn unpack32(x: UInt32) -> Float32 { @intrinsic("f32_from_bits", x) }
        fn pack64(x: Float64) -> UInt64 { @intrinsic("f64_to_bits", x) }
        fn unpack64(x: UInt64) -> Float64 { @intrinsic("f64_from_bits", x) }
    "#,
    )
    .unwrap();
    let archived = reopen(&module).unwrap();
    for m in [&module, &archived] {
        for bits in [0_u32, 1, 0x8000_0001, 0x7fff_ffff, 0xffff_ffff] {
            let x = run(m, "unpack32", Value::from_i64(i64::from(bits))).unwrap();
            assert_eq!(
                run(m, "pack32", x).unwrap().try_as_i64(),
                Some(i64::from(bits))
            );
        }
        for bits in [
            0_u64,
            1,
            0x8000_0000_0000_0001,
            (-2.5_f64).to_bits(),
            1.75_f64.to_bits(),
        ] {
            let x = run(m, "unpack64", Value::from_i64(bits as i64)).unwrap();
            assert_eq!(run(m, "pack64", x).unwrap().try_as_i64(), Some(bits as i64));
        }
        for (function, operation, expected, wrong) in [
            ("pack32", "F32ToBits", "Float32", Value::from_i64(17)),
            ("pack64", "F64ToBits", "Float64", Value::from_i64(17)),
            ("unpack32", "F32FromBits", "UInt32", Value::from_f64(0.0)),
            ("unpack64", "F64FromBits", "UInt64", Value::from_f64(0.0)),
        ] {
            let reference = Value::cbgr_regref(0, 1, false);
            for bad in [
                reference,
                Value::from_bool(false),
                wrong,
                Value::from_u128(1_u128 << 100),
            ] {
                let result = run(m, function, bad);
                assert!(
                    matches!(&result,Err(InterpreterError::TypeMismatch{expected:ty,got,operation:op})
                    if *ty==expected && *op==operation && (!bad.is_cbgr_regref() || *got=="reference")),
                    "{function}: {result:?}"
                );
            }
        }
        for bad in [-1_i64, 1_i64 << 32] {
            assert!(matches!(
                run(m, "unpack32", Value::from_i64(bad)),
                Err(InterpreterError::TypeMismatch {
                    operation: "F32FromBits",
                    ..
                })
            ));
        }
    }
}

#[test]
fn matched_ieee_payload_is_not_a_value_until_dereferenced() {
    let source = r#"
        type Number is Missing | Real(Float64);
        fn read(p: &Number) -> UInt64 {
            match p {
                Real(x) => @intrinsic("f64_to_bits", *x),
                Missing => 0_u64,
            }
        }
        fn projected(x: Float64) -> UInt64 {
            let item = Number.Real(x);
            read(&item)
        }
    "#;
    let valid = compile(source).unwrap();
    let archived = reopen(&valid).unwrap();
    for module in [&valid, &archived] {
        for bits in [
            (-2.5_f64).to_bits(),
            1.75_f64.to_bits(),
            0x8000_0000_0000_0001,
        ] {
            let result = run(module, "projected", Value::from_f64(f64::from_bits(bits))).unwrap();
            assert_eq!(result.try_as_i64(), Some(bits as i64));
        }
    }
    // Inject a bytecode defect after lowering the valid source. The
    // reference itself reaches the operation even though its pointee is valid.
    let mut defect = valid;
    let entry = defect.find_function_by_name("probe.read").unwrap();
    let descriptor = defect.get_function(entry).unwrap();
    let offset = descriptor.bytecode_offset as usize;
    let code = &defect.bytecode[offset..][..descriptor.bytecode_length as usize];
    let mut decoded = decode_instructions(code).unwrap();
    let deref = decoded
        .iter_mut()
        .find(|op| matches!(op, Instruction::Deref { .. }))
        .unwrap();
    let Instruction::Deref { dst, ref_reg } = *deref else {
        unreachable!()
    };
    *deref = Instruction::Mov { dst, src: ref_reg };
    let offset = defect.bytecode.len();
    for op in &decoded {
        encode_instruction(op, &mut defect.bytecode);
    }
    let len = defect.bytecode.len() - offset;
    let descriptor = defect.get_function_mut(entry).unwrap();
    descriptor.bytecode_offset = offset as u32;
    descriptor.bytecode_length = len as u32;
    descriptor.instructions = None;
    let result = run(&defect, "projected", Value::from_f64(-2.5));
    assert!(
        matches!(
            result,
            Err(InterpreterError::TypeMismatch {
                operation: "F64ToBits",
                got: "reference",
                ..
            })
        ),
        "{result:?}"
    );
}
