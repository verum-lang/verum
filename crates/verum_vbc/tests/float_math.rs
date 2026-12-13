//! Typed decimal exponential and nearest-even quotient through source and VBC.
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

fn entry(module: &VbcModule, name: &str) -> FunctionId {
    module
        .functions
        .iter()
        .find(|f| module.get_string(f.name).and_then(|n| n.rsplit('.').next()) == Some(name))
        .unwrap()
        .id
}

#[test]
fn actual_generic_declarations_keep_their_width_witness() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../core/intrinsics/float.vr"
    ));
    let mut ast = Parser::new(source).parse_module().unwrap();
    ast.items.retain(|item| {
        matches!(&item.kind,verum_ast::ItemKind::Function(f)
        if matches!(f.name.name.as_str(), "exp10" | "remquo"))
    });
    assert_eq!(ast.items.len(), 2);
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("core.intrinsics.float"));
    cg.register_stdlib_intrinsics();
    cg.collect_unit_declarations(&[&ast]).unwrap();
    cg.resolve_pending_imports();
    cg.compile_items_into_state(&ast).unwrap();
    let module = cg.finalize_module_from_state().unwrap();
    for m in [&module, &reopen(&module).unwrap()] {
        for name in ["exp10", "remquo"] {
            let f = m.get_function(entry(m, name)).unwrap();
            assert_eq!(f.type_params.len(), 1);
            let start = f.bytecode_offset as usize;
            let body = decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize])
                .unwrap();
            let witness = TypeRef::Generic(f.type_params[0].id);
            assert!(
                body.iter().any(|op| match op {
                    Instruction::Exp10 { type_ref, .. } => name == "exp10" && *type_ref == witness,
                    Instruction::RemQuo { type_ref, .. } =>
                        name == "remquo" && *type_ref == witness,
                    _ => false,
                }),
                "{name}: {body:?}"
            );
            assert!(!body.iter().any(|op| matches!(
                op,
                Instruction::Panic { .. }
                    | Instruction::PanicAt { .. }
                    | Instruction::PanicValue { .. }
            )));
        }
    }
}

const SOURCE: &str = r#"
    fn decimal<T>(x: T) -> T { @intrinsic("exp10", x) }
    fn nearest<T>(x: T, y: T) -> (T, Int) { @intrinsic("remquo", x, y) }
    fn ten(x: Float64) -> Float64 { decimal<Float64>(x) }
    fn narrow(x: Float32) -> Float32 { decimal<Float32>(x) }
    fn fraction(x: Float64, y: Float64) -> Float64 { let (r, q) = nearest<Float64>(x, y); r }
    fn quotient(x: Float64, y: Float64) -> Int { let (r, q) = nearest<Float64>(x, y); q }
    fn fraction32(x: Float32, y: Float32) -> Float32 { let (r, q) = nearest<Float32>(x, y); r }
"#;

#[test]
fn exponent_range_and_input_precision_survive_the_wire() {
    let original = compile(SOURCE).unwrap();
    for m in [original.clone(), reopen(&original).unwrap()] {
        let wide = entry(&m, "ten");
        let small = entry(&m, "narrow");
        let mut vm = Interpreter::new(Shared::new(m).into_arc());
        let mut eval = |id, x| {
            vm.execute_function_with_args(id, &[Value::from_f64(x)])
                .unwrap()
                .try_as_f64()
                .unwrap()
        };
        for (x, expected) in [
            (-0., 1.),
            (0., 1.),
            (2., 100.),
            (-1., 0.1),
            (12., 1e12),
            (308., 1e308),
            (309., f64::INFINITY),
            (-323., 1e-323),
            (-324., 0.),
            (f64::NEG_INFINITY, 0.),
            (f64::INFINITY, f64::INFINITY),
        ] {
            let value = eval(wide, x);
            assert_eq!(value.to_bits(), expected.to_bits(), "10^{x}");
        }
        assert!(eval(wide, f64::NAN).is_nan());
        assert_eq!(eval(small, 39.), f64::INFINITY);
        assert!(eval(wide, 39.).is_finite());
        assert_eq!(eval(small, -45.), f64::from(f32::from_bits(1)));
        assert_eq!(eval(small, 0.5), f64::from(10_f32.sqrt()));
        for x in [-307.37, -11.125, 0.125, 0.5, 13.33, 301.25] {
            assert!(eval(wide, x).to_bits().abs_diff(10_f64.powf(x).to_bits()) <= 2);
        }
    }
}

#[test]
fn quotient_bits_and_ties_are_exact_even_for_an_overflowing_ratio() {
    let original = compile(SOURCE).unwrap();
    for m in [original.clone(), reopen(&original).unwrap()] {
        let rem = entry(&m, "fraction");
        let rem32 = entry(&m, "fraction32");
        let quo = entry(&m, "quotient");
        let mut vm = Interpreter::new(Shared::new(m).into_arc());
        let mut eval = |id, x, y| {
            vm.execute_function_with_args(id, &[Value::from_f64(x), Value::from_f64(y)])
                .unwrap()
        };
        let tiny = f64::from_bits(1);
        for (x, y, r, q) in [
            (5., 2., 1., 2),
            (7., 2., -1., 4),
            (-7., 2., 1., -4),
            (7., -2., -1., -4),
            (-7., -2., 1., 4),
            (-0., 3., -0., 0),
            (-6., 2., -0., -3),
            (3., f64::INFINITY, 3., 0),
            (255., 2., -1., 0),
            (259., 2., -1., 2),
            (f64::MAX, 3., -1., 43),
            (f64::MAX, 3. * tiny, -tiny, 43),
            (3. * tiny, 2. * tiny, -tiny, 2),
        ] {
            assert_eq!(
                eval(rem, x, y).try_as_f64().unwrap().to_bits(),
                r.to_bits(),
                "{x}/{y}"
            );
            assert_eq!(eval(quo, x, y).try_as_i64(), Some(q), "{x}/{y}");
        }
        for (x, y) in [
            (1., -0.),
            (f64::INFINITY, 1.),
            (f64::NAN, 1.),
            (1., f64::NAN),
        ] {
            assert!(eval(rem, x, y).try_as_f64().unwrap().is_nan());
            assert_eq!(eval(quo, x, y).try_as_i64(), Some(0));
        }
        assert_eq!(eval(rem32, 16777217., 2.).try_as_f64(), Some(0.));
        assert_eq!(eval(rem, 16777217., 2.).try_as_f64(), Some(1.));
    }
}

#[test]
fn signatures_and_actual_carriers_cannot_substitute_an_integer_or_a_different_width() {
    for source in [
        r#"fn bad(x: Int) -> Int { @intrinsic("exp10", x) }"#,
        r#"fn bad(x: Float32) -> Float64 { @intrinsic("exp10", x) }"#,
        r#"fn bad(x: Float64, y: Float32) -> (Float64, Int) { @intrinsic("remquo", x, y) }"#,
        r#"fn bad(x: Float64) -> (Float64, Bool) { @intrinsic("remquo", x, x) }"#,
        r#"fn bad(x: Float64) -> Float64 { @intrinsic("remquo", x) }"#,
        r#"fn bad<T>(x: List<T>) -> List<T> { @intrinsic("exp10", x) }"#,
    ] {
        assert!(compile(source).is_err(), "{source}");
    }
    let m = compile(
        r#"
        fn decimal<T>(x: T) -> T { @intrinsic("exp10", x) }
        fn wrong(x: Int) -> Int { decimal<Int>(x) }
    "#,
    )
    .unwrap();
    let id = entry(&m, "wrong");
    let error = Interpreter::new(Shared::new(m).into_arc())
        .execute_function_with_args(id, &[Value::from_i64(42)])
        .unwrap_err();
    assert!(
        error.to_string().contains("requires Float32 or Float64"),
        "{error}"
    );
}

fn program(op: Instruction) -> VbcModule {
    let mut m = VbcModule::new("probe".into());
    let mut f = FunctionDescriptor::new(m.intern_string("probe"));
    for instr in [
        Instruction::LoadSmallI {
            dst: Reg(127),
            value: 3,
        },
        op,
        Instruction::Ret { value: Reg(129) },
    ] {
        encode_instruction(&instr, &mut m.bytecode);
    }
    f.bytecode_length = m.bytecode.len() as u32;
    f.register_count = 130;
    m.add_function(f);
    m
}

#[test]
fn malformed_width_scope_registers_and_truncated_operands_are_rejected() {
    for binary in [false, true] {
        let operation = |type_ref, dst, src| {
            if binary {
                Instruction::RemQuo {
                    dst,
                    a: Reg(127),
                    b: src,
                    type_ref,
                }
            } else {
                Instruction::Exp10 { dst, src, type_ref }
            }
        };
        let ty = TypeRef::Concrete(TypeId::F64);
        let mut m = program(operation(ty.clone(), Reg(129), Reg(127)));
        let mut pos = 0;
        decode_instruction(&m.bytecode, &mut pos).unwrap();
        let start = pos;
        decode_instruction(&m.bytecode, &mut pos).unwrap();
        for end in start..pos {
            assert!(decode_instruction(&m.bytecode[start..end], &mut 0).is_err());
        }
        let error = Interpreter::new(Shared::new(m.clone()).into_arc())
            .execute_function(FunctionId(0))
            .unwrap_err();
        assert!(
            matches!(error, InterpreterError::InvalidOperand { .. }),
            "{error}"
        );
        m.header.version_minor = verum_vbc::format::FLOAT_MATH_VERSION - 1;
        assert!(verum_vbc::validate::validate_module(&m).is_err());
        for bad in [
            TypeRef::Concrete(TypeId::INT),
            TypeRef::Concrete(TypeId::PTR),
            TypeRef::Generic(TypeParamId(0)),
            TypeRef::Instantiated {
                base: TypeId::LIST,
                args: vec![ty.clone()],
            },
        ] {
            assert!(reopen(&program(operation(bad, Reg(129), Reg(127)))).is_err());
        }
        for (dst, src) in [(Reg(130), Reg(127)), (Reg(129), Reg(130))] {
            assert!(reopen(&program(operation(ty.clone(), dst, src))).is_err());
        }
    }
}

#[test]
fn remap_relocates_each_declared_alias() {
    struct Shift;
    impl IdRemap for Shift {
        fn map_type_id(&self, id: TypeId) -> TypeId {
            TypeId(id.0 + 100)
        }
    }
    for mut op in [
        Instruction::Exp10 {
            dst: Reg(0),
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId(321)),
        },
        Instruction::RemQuo {
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
            type_ref: TypeRef::Concrete(TypeId(321)),
        },
    ] {
        rewrite_instruction_ids(&mut op, &Shift);
        match op {
            Instruction::Exp10 { type_ref, .. } | Instruction::RemQuo { type_ref, .. } => {
                assert_eq!(type_ref, TypeRef::Concrete(TypeId(421)))
            }
            _ => unreachable!(),
        }
    }
}

#[test]
fn a_valid_precision_cannot_be_substituted_for_a_different_parameter() {
    let m = compile(
        r#"
        fn decimal(x: Float32) -> Float32 { @intrinsic("exp10", x) }
        fn pair(x: Float32, y: Float32) -> (Float32, Int) { @intrinsic("remquo", x, y) }
    "#,
    )
    .unwrap();
    let original = reopen(&m).unwrap();
    verum_vbc::validate::validate_module(&original).unwrap();
    for name in ["decimal", "pair"] {
        let mut m = original.clone();
        let id = entry(&m, name);
        let f = m.get_function(id).unwrap();
        let mut cursor = f.bytecode_offset as usize;
        let end = cursor + f.bytecode_length as usize;
        let mut changed = false;
        while cursor < end {
            let start = cursor;
            let mut op = decode_instruction(&m.bytecode, &mut cursor).unwrap();
            let witness = match &mut op {
                Instruction::Exp10 { type_ref, .. } | Instruction::RemQuo { type_ref, .. } => {
                    type_ref
                }
                _ => continue,
            };
            assert_eq!(*witness, TypeRef::Concrete(TypeId::F32));
            *witness = TypeRef::Concrete(TypeId::F64);
            let mut bytes = Default::default();
            encode_instruction(&op, &mut bytes);
            m.bytecode[start..cursor].copy_from_slice(&bytes);
            changed = true;
        }
        assert!(changed);
        m.get_function_mut(id).unwrap().instructions = None;
        let error = verum_vbc::validate::validate_module(&m).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("floating type witness conflicts"),
            "{error}"
        );
        assert!(reopen(&m).is_err());
    }
}
