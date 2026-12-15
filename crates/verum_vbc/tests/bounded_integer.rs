//! Generic integer intrinsics retain the declared range at the VBC boundary.
#![cfg(feature = "codegen")]
use verum_common::{List, Shared, Text};
use verum_fast_parser::Parser;
use verum_vbc::{
    ArchiveBuilder, FunctionId, Instruction, Value, VbcModule,
    bytecode::{decode_instruction, decode_instructions, encode_instruction},
    codegen::{CodegenConfig, CodegenError, VbcCodegen},
    instruction::{BoundedIntegerOp, Reg},
    interpreter::Interpreter,
    module::FunctionDescriptor,
    types::{TypeId, TypeParamId, TypeRef},
};

fn compile(source: &str) -> Result<VbcModule, CodegenError> {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut options = CodegenConfig::new("probe");
    options.strict_codegen = true;
    VbcCodegen::with_config(options).compile_module(&ast)
}

fn reopen(module: &VbcModule) -> VbcModule {
    let mut builder = ArchiveBuilder::new().with_compression();
    builder.add_module(&module.name, module, &[]).unwrap();
    builder.finish().load_module_by_index(0).unwrap()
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
fn actual_free_intrinsics_keep_the_binder_and_the_mounted_width() {
    use verum_vbc::codegen::ItemFailurePolicy;
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../core/intrinsics/arithmetic.vr"
    ));
    let mut library = Parser::new(source).parse_module().unwrap();
    let names = [
        "checked_add",
        "checked_sub",
        "checked_mul",
        "saturating_add",
        "saturating_sub",
        "saturating_mul",
    ];
    library.items.retain(|item| {
        matches!(&item.kind, verum_ast::ItemKind::Module(decl) if decl.items.is_none())
            || matches!(&item.kind, verum_ast::ItemKind::Function(f) if names.contains(&f.name.name.as_str()))
    });
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../core/base/maybe.vr"
    ));
    let mut maybe = Parser::new(source).parse_module().unwrap();
    maybe.items.retain(|item| {
        matches!(&item.kind, verum_ast::ItemKind::Module(decl) if decl.items.is_none())
            || item
                .kind
                .type_or_protocol_name()
                .is_some_and(|n| n.as_str() == "Maybe")
    });
    let client = Parser::new(
        r#"
        module probe;
        mount core.base.maybe.Maybe;
        mount core.intrinsics.arithmetic.{checked_add, saturating_add};
        fn narrow() -> Int {
            let a: UInt8 = 250_u8;
            let b: UInt8 = 10_u8;
            match checked_add(a, b) {
                Maybe.None => saturating_add(a, b) as Int,
                Maybe.Some(_) => 0,
            }
        }
        fn literal() -> Int { saturating_add(250_u8, 10_u8) as Int }
        fn contextual(a: UInt8) -> UInt8 { saturating_add(a, 10) }
    "#,
    )
    .parse_module()
    .unwrap();
    let units = List::from_iter([&maybe, &library, &client]);
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("probe"));
    cg.register_stdlib_intrinsics();
    cg.collect_unit_declarations(&units).unwrap();
    cg.resolve_pending_imports();
    cg.compile_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    let module = cg.finalize_module_from_state().unwrap();
    for image in [module.clone(), reopen(&module)] {
        for name in names {
            let f = image.get_function(entry(&image, name)).unwrap();
            let start = f.bytecode_offset as usize;
            let ops =
                decode_instructions(&image.bytecode[start..start + f.bytecode_length as usize])
                    .unwrap();
            assert_eq!(f.type_params.len(), 1);
            assert!(
                ops.iter().any(|op| matches!(op,
                Instruction::BoundedInteger { type_ref: TypeRef::Generic(id), .. }
                    if *id == f.type_params[0].id)),
                "{name}: {ops:?}"
            );
        }
        let image = Shared::new(image).into_arc();
        for name in ["narrow", "literal", "contextual"] {
            let args = [Value::from_i64(250)];
            let args = if name == "contextual" {
                args.as_slice()
            } else {
                &[]
            };
            let value = Interpreter::new(image.clone())
                .execute_function_with_args(entry(&image, name), args)
                .unwrap();
            assert_eq!(value.try_as_i64(), Some(255), "{name}");
        }
    }
}

#[test]
fn overflow_and_in_range_edges_include_unsigned_words_with_the_high_bit_set() {
    for signed in [false, true] {
        for width in [8, 16, 32, 64] {
            let ty = format!("{}Int{width}", if signed { "" } else { "U" });
            let bound = 1i128 << (width - i32::from(signed));
            let low = if signed { -bound } else { 0 };
            let high = bound - 1;
            let mut source = Text::from("type Maybe<T> is None | Some(T);\n");
            for op in ["add", "sub", "mul"] {
                source.push_str(&format!(
                    r#"
                    fn sat_{op}(a: {ty}, b: {ty}) -> {ty} {{
                        @intrinsic("saturating_{op}", a, b)
                    }}
                    fn check_{op}(a: {ty}, b: {ty}, fits: Bool, expected: {ty}) -> Bool {{
                        match @intrinsic("checked_{op}", a, b) {{
                            Maybe.Some(value) => fits && value == expected,
                            Maybe.None => !fits,
                        }}
                    }}
                "#
                ));
            }
            let module = compile(&source).unwrap();
            for image in [module.clone(), reopen(&module)] {
                let image = Shared::new(image).into_arc();
                let mut vm = Interpreter::new(image.clone());
                for (x, y) in [
                    (high, 1),
                    (high, 2),
                    (high, high),
                    (low, 1),
                    (low, 2),
                    (low, low),
                    (high - 1, 1),
                    (high / 2, 2),
                    (0, 10),
                    (7, 5),
                ] {
                    for (op, exact) in [
                        ("add", x.checked_add(y)),
                        ("sub", x.checked_sub(y)),
                        ("mul", x.checked_mul(y)),
                    ] {
                        let fits = exact.is_some_and(|z| (low..=high).contains(&z));
                        let result = exact.unwrap_or(i128::MAX).clamp(low, high) as i64;
                        let args = [
                            Value::from_i64(x as i64),
                            Value::from_i64(y as i64),
                            Value::from_bool(fits),
                            Value::from_i64(result),
                        ];
                        let value = vm
                            .execute_function_with_args(
                                entry(&image, &format!("sat_{op}")),
                                &args[..2],
                            )
                            .unwrap();
                        assert_eq!(value.try_as_i64(), Some(result), "{ty} {x} {op} {y}");
                        let valid = vm
                            .execute_function_with_args(
                                entry(&image, &format!("check_{op}")),
                                &args,
                            )
                            .unwrap();
                        assert_eq!(valid.try_as_bool(), Some(true), "{ty} checked {x} {op} {y}");
                    }
                }
            }
        }
    }
}

#[test]
fn the_wire_rejects_unknown_modes_truncation_and_unproved_layouts() {
    let operation = |type_ref| Instruction::BoundedInteger {
        op: BoundedIntegerOp::SaturatingAdd,
        dst: Reg(129),
        a: Reg(127),
        b: Reg(128),
        type_ref,
    };
    let valid = operation(TypeRef::Concrete(TypeId::U8));
    let mut bytes = Vec::new();
    encode_instruction(&valid, &mut bytes);
    assert_eq!(decode_instruction(&bytes, &mut 0).unwrap(), valid);
    for end in 0..bytes.len() {
        assert!(decode_instruction(&bytes[..end], &mut 0).is_err());
    }
    bytes[2] = 255;
    assert!(decode_instruction(&bytes, &mut 0).is_err());
    let raw = |op: Instruction| {
        let mut m = VbcModule::new("probe".into());
        let mut f = FunctionDescriptor::new(m.intern_string("probe"));
        for op in [
            Instruction::LoadI {
                dst: Reg(127),
                value: 250,
            },
            Instruction::LoadI {
                dst: Reg(128),
                value: 10,
            },
            op,
            Instruction::Ret { value: Reg(129) },
        ] {
            encode_instruction(&op, &mut m.bytecode);
        }
        f.bytecode_length = m.bytecode.len() as u32;
        f.register_count = 130;
        m.add_function(f);
        m.header.function_table_count = 1;
        m
    };
    let mut image = raw(valid);
    let execute =
        |m: VbcModule| Interpreter::new(Shared::new(m).into_arc()).execute_function(FunctionId(0));
    verum_vbc::validate::validate_module(&image).unwrap();
    assert_eq!(execute(image.clone()).unwrap().try_as_i64(), Some(255));
    image.header.version_minor = verum_vbc::format::BOUNDED_INTEGER_VERSION - 1;
    assert!(verum_vbc::validate::validate_module(&image).is_err());
    assert!(execute(image).is_err());
    // 2.146 used the ArithExtended prefix with explicit width/signed
    // trailer. Preserve its original meaning, including a wide operand.
    for (width, signed, expected) in [(8, 0, 255), (64, 1, 260)] {
        let legacy = Instruction::ArithExtended {
            sub_op: verum_vbc::instruction::ArithSubOpcode::SaturatingAdd as u8,
            operands: vec![0x80, 129, 127, 0x80, 128, width, signed],
        };
        let mut old = raw(legacy.clone());
        old.header.version_minor = 146;
        verum_vbc::validate::validate_module(&old).unwrap();
        let decoded = decode_instructions(&old.bytecode).unwrap();
        assert_eq!(decoded[2], legacy);
        assert_eq!(execute(old).unwrap().try_as_i64(), Some(expected));
    }
    for ty in [
        TypeRef::Concrete(TypeId::FLOAT),
        TypeRef::Concrete(TypeId::BOOL),
        TypeRef::Concrete(TypeId::U128),
        TypeRef::Generic(TypeParamId(0)),
    ] {
        let bad = raw(operation(ty));
        assert!(verum_vbc::validate::validate_module(&bad).is_err());
        assert!(execute(bad).is_err());
    }
    for src in [
        r#"fn bad(a: UInt8, b: Int8) -> UInt8 { @intrinsic("saturating_add", a, b) }"#,
        r#"fn bad(a: UInt8, b: UInt16) -> UInt8 { @intrinsic("saturating_add", a, b) }"#,
        r#"fn bad(a: UInt8, b: UInt8) -> UInt16 { @intrinsic("saturating_add", a, b) }"#,
        r#"fn bad(a: UInt8, b: UInt8) -> UInt8 { @intrinsic("checked_add", a, b) }"#,
        r#"fn bad<T, U>(a: T, b: U) -> T { @intrinsic("saturating_add", a, b) }"#,
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn forged_integer_parameter_is_rejected_by_vm_and_validator() {
    let valid =
        compile(r#"fn probe(a: UInt8, b: UInt8) -> UInt8 { @intrinsic("saturating_mul", a, b) }"#)
            .unwrap();
    let entry = entry(&valid, "probe");
    let args = [Value::from_i64(250), Value::from_i64(2)];
    let run = |image: VbcModule| {
        Interpreter::new(Shared::new(image).into_arc()).execute_function_with_args(entry, &args)
    };
    verum_vbc::validate::validate_module(&valid).unwrap();
    assert_eq!(run(valid.clone()).unwrap().try_as_i64(), Some(255));
    for forged in [TypeId::I8, TypeId::U16, TypeId::U64] {
        let mut bad = valid.clone();
        let f = bad.get_function(entry).unwrap();
        let start = f.bytecode_offset as usize;
        let end = start + f.bytecode_length as usize;
        let mut code = decode_instructions(&bad.bytecode[start..end]).unwrap();
        let mut bytes = Vec::new();
        for op in &mut code {
            if let Instruction::BoundedInteger { type_ref, .. } = op {
                *type_ref = TypeRef::Concrete(forged);
            }
            encode_instruction(op, &mut bytes);
        }
        assert_ne!(bytes, &bad.bytecode[start..end]);
        bad.bytecode[start..end].copy_from_slice(&bytes);
        assert!(verum_vbc::validate::validate_module(&bad).is_err());
        assert!(run(bad).is_err());
    }
}
