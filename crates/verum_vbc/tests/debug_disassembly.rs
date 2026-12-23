//! A listing is the decoded body of the selected linked slot. Obtaining it
//! must not execute the target or concatenate adjacent bodies.
use verum_common::Shared;
use verum_vbc::{
    FunctionId, Instruction as I, VbcModule,
    bytecode::encode_instruction,
    disassemble::{INVALID_FUNCTION, disassemble_module, runtime_listing},
    error::VbcError,
    instruction::{Reg, SysSubOpcode},
    interpreter::{Interpreter, InterpreterError},
    module::{Constant, FunctionDescriptor},
    types::{TypeId, TypeRef},
};

fn operation(payload: &[u8]) -> I {
    I::SysExtended {
        sub_op: SysSubOpcode::DebugDisassemble.to_byte(),
        operands: payload.into(),
    }
}

fn append(m: &mut VbcModule, name: &str, ty: TypeId, body: &[I]) {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(m.functions.len() as u32);
    f.return_type = TypeRef::Concrete(ty);
    f.register_count = 130;
    f.bytecode_offset = m.bytecode.len() as u32;
    for op in body {
        encode_instruction(op, &mut m.bytecode);
    }
    f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
    m.header.function_table_count = f.id.0 + 1;
    m.add_function(f);
}

const PAYLOAD: &[u8] = &[0x80, 129, 0];

fn program(id: i64, payload: &[u8]) -> VbcModule {
    let mut m = VbcModule::new("listing".into());
    append(
        &mut m,
        "probe",
        TypeId::TEXT,
        &[
            I::LoadI {
                dst: Reg(0),
                value: id,
            },
            operation(payload),
            I::Ret { value: Reg(129) },
        ],
    );
    append(
        &mut m,
        "selected",
        TypeId::INT,
        &[
            I::LoadI {
                dst: Reg(1),
                value: 37,
            },
            I::Ret { value: Reg(1) },
        ],
    );
    m
}

#[test]
fn selected_slot_decodes_to_guest_text() {
    assert_eq!(
        operation(PAYLOAD).intrinsic_result_type(),
        Some((Reg(129), TypeRef::Concrete(TypeId::TEXT)))
    );
    for id in [0, 1] {
        let m = program(id, PAYLOAD);
        let expected = runtime_listing(&m, FunctionId(id as u32)).unwrap().unwrap();
        let mut vm = Interpreter::try_new_validated(Shared::new(m).into_arc()).unwrap();
        let text = vm.execute_function(FunctionId(0)).unwrap();
        let result = vm.read_text(text).expect("guest Text");
        assert_eq!(result.as_str(), expected.as_str());
        assert_eq!(vm.state.global_instruction_count, 3);
        if id == 0 {
            assert!(
                result.starts_with("; fn probe(") && result.contains("DEBUG_DISASSEMBLE r129, r0")
            );
            assert!(!result.contains("selected"));
        } else {
            assert!(result.starts_with("; fn selected(") && result.contains("id=1,"));
            assert!(result.contains("0000  LOAD_I    r1, 37") && result.contains("RET       r1"));
            assert!(!result.contains("probe"));
        }
    }
}

#[test]
fn unicode_constant_previews_escape_control_characters_and_keep_the_next_instruction() {
    let special = "α\0\n\"\\\r";
    let prefix = format!("{special}{}", "界".repeat(57 - special.chars().count()));
    for (suffix, marker) in [("abc", ""), ("abcd", "...")] {
        // At 60 characters the complete literal fits, even when it exceeds 60 bytes.
        let mut m = program(2, PAYLOAD);
        let literal = format!("{prefix}{suffix}");
        let id = m.intern_string(&literal);
        let constant = m.add_constant(Constant::String(id));
        m.header.constant_pool_count = constant.0 + 1;
        append(
            &mut m,
            "literal",
            TypeId::TEXT,
            &[
                I::LoadK {
                    dst: Reg(0),
                    const_id: constant.0,
                },
                I::Ret { value: Reg(0) },
            ],
        );
        let value = if marker.is_empty() { &literal } else { &prefix };
        let expected = format!("String({value:?}{marker})");
        let dump = disassemble_module(&m);
        assert_eq!(dump.matches(expected.as_str()).count(), 2, "{dump}");
        let mut vm = Interpreter::try_new_validated(Shared::new(m).into_arc()).unwrap();
        let result = vm.execute_function(FunctionId(0)).unwrap();
        let text = vm.read_text(result).unwrap();
        assert_eq!(text.lines().count(), 3, "{text}");
        assert!(!text.contains('\0') && !text.contains('\r'), "{text:?}");
        let line = text.lines().nth(1).unwrap();
        assert!(
            line.ends_with(&expected) && line.contains(r#"\0\n\"\\\r"#),
            "{line}"
        );
        assert!(text.lines().last().unwrap().ends_with("RET       r0"));
    }
}

#[test]
fn runtime_prefers_wire_and_checks_the_decoded_body_when_it_is_the_only_source() {
    let mut m = program(1, PAYLOAD);
    m.functions[0].instructions = Some([operation(&[1, 0])].into());
    let listing = |module: &VbcModule| runtime_listing(module, FunctionId(0)).unwrap().unwrap();
    assert!(listing(&m).contains("DEBUG_DISASSEMBLE r129, r0"));
    m.functions[0].bytecode_length = 0;
    assert!(listing(&m).contains("DEBUG_DISASSEMBLE r1, r0"));
}

#[test]
fn invalid_ids_and_bodies_do_not_yield_a_header_or_an_adjacent_function() {
    for id in [-1, 2, i64::from(u32::MAX), 1_i64 << 32] {
        let mut vm =
            Interpreter::try_new_validated(Shared::new(program(id, PAYLOAD)).into_arc()).unwrap();
        assert!(
            matches!(vm.execute_function(FunctionId(0)),Err(InterpreterError::Panic {message,..}) if message==INVALID_FUNCTION),
            "{id}"
        );
    }
    let mut m = program(1, PAYLOAD);
    m.functions[1].id = FunctionId(0);
    assert!(runtime_listing(&m, FunctionId(1)).unwrap().is_none());
    m.functions[1].id = FunctionId(1);
    m.functions[1].bytecode_length = 0;
    assert!(runtime_listing(&m, FunctionId(1)).unwrap().is_none());
    m.functions[1].bytecode_length = 1;
    assert!(runtime_listing(&m, FunctionId(1)).is_err());
    m.functions[1].bytecode_length = u32::MAX;
    assert!(runtime_listing(&m, FunctionId(1)).is_err());
}

#[test]
fn malformed_registers_and_old_images_are_refused_by_validation_listing_and_dispatch() {
    for payload in [
        &[][..],
        &[1],
        &[1, 0x80],
        &[1, 0, 0],
        &[0x80, 1, 0],
        &[1, 0x80, 0],
        &[0x80, 130, 0],
        &[1, 0x80, 130],
        &[0xc0, 0, 0],
        &[0, 0xc0, 0],
        PAYLOAD,
    ] {
        let mut m = program(1, payload);
        if payload == PAYLOAD {
            m.header.version_minor = verum_vbc::format::DISASSEMBLY_VERSION - 1;
        }
        assert!(
            verum_vbc::validate::validate_module(&m).is_err(),
            "{payload:?}"
        );
        let mut target = m.clone();
        for cached in [false, true] {
            if cached {
                target.functions[0].bytecode_length = 0;
                target.functions[0].instructions =
                    Some([I::LoadUnit { dst: Reg(0) }, operation(payload)].into());
            }
            let error = runtime_listing(&target, FunctionId(0)).unwrap_err();
            match error {
                VbcError::InvalidInstructionEncoding { offset, reason } => {
                    assert!(
                        offset > 0 && reason.contains("DEBUG_DISASSEMBLE"),
                        "{reason}"
                    );
                }
                VbcError::RegisterOutOfBounds {
                    reg: 130, max: 130, ..
                } => {}
                other => panic!("{payload:?} cached={cached}: {other}"),
            }
            // The diagnostic dump remains useful, and a broken neighbor must
            // not make the valid slot uninspectable.
            assert!(disassemble_module(&target).contains("DEBUG_DISASSEMBLE <"));
            assert!(
                runtime_listing(&target, FunctionId(1))
                    .unwrap()
                    .unwrap()
                    .contains("RET       r1")
            );
        }
        let mut vm = Interpreter::new(Shared::new(m).into_arc());
        assert!(
            matches!(
                vm.execute_function(FunctionId(0)),
                Err(InterpreterError::InvalidBytecode { .. }
                    | InterpreterError::InvalidOperand { .. })
            ),
            "{payload:?}"
        );
    }
}

#[cfg(feature = "codegen")]
#[test]
fn alias_and_text_abi_survive_archive_roundtrip() {
    use verum_fast_parser::Parser;
    use verum_vbc::{
        Value,
        codegen::{CodegenConfig, VbcCodegen},
    };
    let compile = |source: &str| {
        let ast = Parser::new(source).parse_module().unwrap();
        VbcCodegen::with_config(CodegenConfig::new("listing")).compile_module(&ast)
    };
    let source = compile(
        r#"
        module listing;
        public type FunctionId is U32;
        public fn disassemble_function(func_id: FunctionId) -> Text {
            @vbc(DEBUG_DISASSEMBLE, func_id)
        }
        public fn answer() -> Int { 37 }
    "#,
    )
    .unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for m in [source, wire] {
        let probe = m
            .find_function_by_name("listing.disassemble_function")
            .unwrap();
        let target = m.find_function_by_name("listing.answer").unwrap();
        let mut vm = Interpreter::try_new_validated(Shared::new(m).into_arc()).unwrap();
        let result = vm
            .execute_function_with_args(probe, &[Value::from_i64(i64::from(target.0))])
            .unwrap();
        let text = vm.read_text(result).unwrap();
        assert!(
            text.starts_with("; fn listing.answer(") && text.contains("RET "),
            "{text}"
        );
        // The low word of this invalid carrier names a real slot.
        let wide = Value::from_u128((1_u128 << 96) | u128::from(target.0));
        assert!(
            matches!(vm.execute_function_with_args(probe,&[wide]), Err(InterpreterError::Panic{message,..}) if message==INVALID_FUNCTION)
        );
    }
    for source in [
        r#"@intrinsic("DEBUG_DISASSEMBLE") fn wrong() -> Text;"#,
        r#"@intrinsic("DEBUG_DISASSEMBLE") fn wrong(id: Int) -> Text;"#,
        r#"@intrinsic("DEBUG_DISASSEMBLE") fn wrong(id: U32) -> Bool;"#,
    ] {
        assert!(compile(source).is_err(), "{source}");
    }
}
