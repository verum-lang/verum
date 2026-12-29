//! The collection handlers must publish exactly one complete operand group,
//! or leave the frame at the first byte of the failing operand.
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::ArithSubOpcode,
    interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
    serialize::serialize_module,
    types::{FieldDescriptor, TypeDescriptor, TypeKind},
};

const ENTRY: FunctionId = FunctionId(0);

fn program(ops: &[I]) -> VbcModule {
    let mut module = VbcModule::new("collection_operands".into());
    let mut function = FunctionDescriptor::new(module.intern_string("access"));
    function.id = ENTRY;
    function.register_count = 310;
    function.return_type = TypeRef::Concrete(TypeId::INT);
    function.bytecode_length = encode_instructions_with_fixup(ops, &mut module.bytecode) as u32;
    module.add_function(function);
    module.header.function_table_count = 1;
    module
}

fn accesses(base: u16, field_idx: u32) -> [I; 4] {
    let arr = Reg(base);
    let idx = Reg(base + 1);
    let obj = Reg(base + 2);
    [
        I::SetE { arr, idx, value: Reg(base + 3) },
        I::GetE { dst: Reg(base + 4), arr, idx },
        I::SetF { obj, field_idx, value: Reg(base + 4) },
        I::GetF { dst: Reg(base + 5), obj, field_idx },
    ]
}

#[test]
fn narrow_and_wide_accesses_agree_on_assembled_linked_and_loaded_images() {
    for (base, field) in [(0, 1), (300, 129)] {
        let [write_element, read_element, write_field, read_field] = accesses(base, field);
        let ops = [
            I::NewList { dst: Reg(base), capacity_hint: 2 },
            I::LoadI { dst: Reg(base + 1), value: 1 },
            I::ListPush { list: Reg(base), val: Reg(base + 1) },
            I::ListPush { list: Reg(base), val: Reg(base + 1) },
            I::New { dst: Reg(base + 2), type_id: TypeId::FIRST_USER, field_count: field + 1 },
            I::LoadI { dst: Reg(base + 3), value: 73 },
            write_element,
            read_element,
            write_field,
            read_field,
            I::Ret { value: Reg(base + 5) },
        ];
        let mut module = program(&ops);
        let mut record = TypeDescriptor {
            id: TypeId(TypeId::FIRST_USER),
            name: module.intern_string("Packet"),
            kind: TypeKind::Record,
            ..Default::default()
        };
        for i in 0..=field {
            record.fields.push(FieldDescriptor {
                name: module.intern_string(&format!("field_{i}")),
                type_ref: TypeRef::Concrete(TypeId::INT),
                declaration_type: Some(TypeRef::Concrete(TypeId::INT)),
                offset: i * size_of::<Value>() as u32,
                ..Default::default()
            });
        }
        module.types.push(record);
        module.header.type_table_count = module.types.len() as u32;
        let bytes = serialize_module(&module).unwrap();
        let assembled = Interpreter::try_new_validated(module.clone().into()).unwrap();
        let instantiate = |mut image: InterpreterImage| {
            image.prepare_dispatch();
            image.instantiate(InterpreterConfig::default()).unwrap()
        };
        for mut vm in [
            assembled,
            instantiate(InterpreterImage::from_linked(module.into()).unwrap()),
            instantiate(InterpreterImage::decode(&bytes).unwrap()),
        ] {
            for counted in [false, true] {
                vm.state.config.count_instructions = counted;
                let before = vm.state.global_instruction_count;
                let result = vm.execute_function(ENTRY).unwrap();
                assert_eq!(result.try_as_i64(), Some(73));
                assert_eq!(vm.state.global_instruction_count - before, ops.len() as u64);
            }
        }
    }
}

fn check_failure(module: VbcModule, fault: usize, resume: usize) {
    let mut vm = Interpreter::try_new(module.into()).unwrap();
    let error = vm.execute_function(ENTRY).unwrap_err();
    assert!(
        matches!(error, InterpreterError::InvalidBytecode { pc, .. } if pc == fault),
        "{error:?}"
    );
    assert_eq!(vm.state.pc() as usize, resume);
}

fn check_malformed_collection(module: VbcModule, fault: usize) {
    assert!(InterpreterImage::from_linked(module.clone().into()).is_err());
    check_failure(module, fault, fault);
}

#[test]
fn each_truncated_operand_stays_inside_the_function() {
    for (base, field, width) in [(0, 1, 1), (300, 129, 2)] {
        for access in accesses(base, field) {
            let module = program(&[access]);
            assert_eq!(module.bytecode.len(), 1 + 3 * width);
            for end in 1..module.bytecode.len() {
                // Leave the missing bytes physically present after the function.
                let mut truncated = module.clone();
                truncated.functions[0].bytecode_length = end as u32;
                let fault = 1 + (end - 1) / width * width;
                check_malformed_collection(truncated, fault);
            }
        }
    }
}

#[test]
fn field_indices_must_fit_the_wire_width_before_touching_the_receiver() {
    let [_, _, write, read] = accesses(300, u32::MAX);
    for (op, start) in [(write, 3), (read, 5)] {
        let mut module = program(&[op]);
        // Set the first bit above u32::MAX in the fifth varint byte.
        module.bytecode[start + 4] |= 0x10;
        check_malformed_collection(module, start);
    }
}

#[test]
fn register_triple_cannot_borrow_the_following_opcode_as_a_low_byte() {
    // FxHashBytes uses the same read_reg3 inside a length-delimited carrier.
    // The diagnostic points at the operand, the carrier restores its own end.
    let module = program(&[
        I::ArithExtended {
            sub_op: ArithSubOpcode::FxHashBytes as u8,
            operands: vec![0, 1, 0x81],
        },
        I::RetV,
    ]);
    check_failure(module, 5, 6);
}

#[test]
fn variant_projection_indices_keep_their_wire_width_and_error_pc() {
    use verum_vbc::bytecode::decode_instruction;

    for (base, width) in [(0, 1), (135, 2)] {
        let dst = Reg(base);
        let variant = Reg(base + 1);
        let field = u32::MAX;
        for op in [
            I::GetVariantData { dst, variant, field },
            I::GetVariantDataRef { dst, variant, field },
        ] {
            let module = program(&[op.clone(), I::RetV]);
            let mut pc = 0;
            assert_eq!(decode_instruction(&module.bytecode, &mut pc).unwrap(), op);
            let start = 1 + 2 * width;
            assert_eq!(pc, start + 5);
            assert_eq!(decode_instruction(&module.bytecode, &mut pc).unwrap(), I::RetV);
            assert_eq!(pc, module.bytecode.len());
            // This is a valid wire operand, independent of any particular payload.
            InterpreterImage::from_linked(module.clone().into()).unwrap();
            InterpreterImage::decode(&serialize_module(&module).unwrap()).unwrap();

            for end in 1..start + 5 {
                let mut truncated = module.clone();
                truncated.functions[0].bytecode_length = end as u32;
                let fault = if end < start { 1 + (end - 1) / width * width } else { start };
                check_malformed_collection(truncated, fault);
            }
            // The first out-of-range index must not become field zero.
            let mut overflow = module;
            overflow.bytecode[start..start + 5].copy_from_slice(&[0x80, 0x80, 0x80, 0x80, 0x10]);
            let reason = "field index exceeds its wire bound";
            let err = decode_instruction(&overflow.bytecode, &mut 0).unwrap_err();
            assert!(err.to_string().contains(reason), "{err}");
            let wire = serialize_module(&overflow).unwrap();
            let err = InterpreterImage::decode(&wire).err().expect("oversized field");
            assert!(err.to_string().contains(reason), "{err}");
            check_malformed_collection(overflow, start);
        }
    }
}
