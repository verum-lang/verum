#![cfg(feature = "codegen")]

#[path = "fixtures/scalar_jvp.rs"]
mod source;
use verum_vbc::{
    deserialize::deserialize_module_validated, interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn a_failed_nested_recording_releases_its_scope_before_the_next_request() {
    let module = source::program(&[
        ("autodiff_scalar_jvp", source::NUMERICAL),
        ("autodiff_nested_jvp", source::NESTED),
        ("autodiff_jvp_carrier", source::COMPOSITE),
    ]);
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for (tier, module) in [("source", module), ("wire", wire)] {
        let public = module
            .find_function_by_name("autodiff_scalar_jvp.main")
            .unwrap();
        let nested = module
            .find_function_by_name("autodiff_nested_jvp.probe_nested")
            .unwrap();
        let open = module
            .find_function_by_name("autodiff_nested_jvp.leave_open")
            .unwrap();
        let pair = module
            .find_function_by_name("autodiff_jvp_carrier.probe_pair")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(
            vm.execute_function(public).unwrap().try_as_i64(),
            Some(73),
            "{tier}"
        );
        let error = vm.execute_function(nested).unwrap_err();
        assert!(
            error.to_string().contains("nested gradient recordings"),
            "{tier}: {error}"
        );
        let error = vm
            .execute_function_with_args(
                open,
                &[
                    verum_vbc::Value::from_f64(2.0),
                    verum_vbc::Value::from_f64(1.0),
                ],
            )
            .unwrap_err();
        assert!(
            error.to_string().contains("owning frame"),
            "{tier}: {error}"
        );
        let error = vm.execute_function(pair).unwrap_err();
        assert!(
            error.to_string().contains("expected a Float primal"),
            "{tier}: {error}"
        );
        assert_eq!(
            vm.execute_function(public).unwrap().try_as_i64(),
            Some(73),
            "{tier} recovery"
        );
    }
}

#[test]
fn forward_result_validates_its_envelope_registers_and_minimum_reader() {
    use verum_vbc::{
        Reg,
        encoding::{decode_jvp_registers, encode_reg, encode_varint},
        instruction::MlSubOpcode,
    };
    let mut operands = Vec::new();
    for n in [130, 12, 513] {
        encode_reg(Reg(n), &mut operands);
    }
    let mut raw = vec![MlSubOpcode::JvpFinish as u8];
    encode_varint(operands.len() as u64, &mut raw);
    raw.extend_from_slice(&operands);
    assert_eq!(
        decode_jvp_registers(&raw).unwrap(),
        [Reg(130), Reg(12), Reg(513)]
    );
    for length in 0..raw.len() {
        assert!(decode_jvp_registers(&raw[..length]).is_err());
    }
    raw.push(0);
    assert!(decode_jvp_registers(&raw).is_err());
    let source = source::program(&[("autodiff_scalar_jvp", source::NUMERICAL)]);
    let mut bytes = serialize_module(&source).unwrap();
    bytes[6..8].copy_from_slice(&(verum_vbc::format::FORWARD_TANGENT_VERSION - 1).to_le_bytes());
    let error = deserialize_module_validated(&bytes).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("seeded forward-mode differentiation requires VBC 2.107"),
        "{error}"
    );
}

#[test]
fn legacy_unseeded_scope_keeps_its_meaning_after_reserialization() {
    use verum_vbc::{
        FunctionDescriptor, Instruction, Reg, TypeId, TypeRef, VbcModule,
        bytecode::encode_instructions,
        encoding::{encode_reg, encode_varint},
        instruction::{MlSubOpcode, Opcode},
    };

    fn legacy(sub: MlSubOpcode, registers: &[Reg]) -> Instruction {
        let mut operands = Vec::new();
        for &reg in registers {
            encode_reg(reg, &mut operands);
        }
        let mut data = vec![sub as u8];
        encode_varint(operands.len() as u64, &mut data);
        data.extend_from_slice(&operands);
        Instruction::Raw {
            opcode: Opcode::MlExtended,
            data,
        }
    }

    let mut source = VbcModule::new("legacy_jvp".into());
    let mut entry = FunctionDescriptor::new(source.intern_string("main"));
    entry.register_count = 3;
    entry.return_type = TypeRef::Concrete(TypeId::I64);
    // Both unused inputs were legal in 2.106. A seeded operation would
    // reject these carriers before reading the matching legacy JvpEnd.
    let mut code = Vec::new();
    encode_instructions(
        &[
            Instruction::LoadI {
                dst: Reg(1),
                value: 13,
            },
            Instruction::LoadUnit { dst: Reg(2) },
            legacy(MlSubOpcode::JvpBegin, &[Reg(0), Reg(1), Reg(2)]),
            legacy(MlSubOpcode::JvpEnd, &[Reg(2), Reg(0)]),
            Instruction::Ret { value: Reg(2) },
        ],
        &mut code,
    );
    entry.bytecode_offset = source.append_bytecode(&code);
    entry.bytecode_length = code.len() as u32;
    let id = source.add_function(entry);
    let mut bytes = serialize_module(&source).unwrap();
    bytes[6..8].copy_from_slice(&106u16.to_le_bytes());
    let old = deserialize_module_validated(&bytes).unwrap();
    let current = deserialize_module_validated(&serialize_module(&old).unwrap()).unwrap();
    for module in [old, current] {
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(0));
    }
}
