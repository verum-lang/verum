//! Positive and negative contract tests for `Opcode::NewG` (`0x61`) across
//! encoder, decoder, validator, and Tier-0 interpreter (T6748).

use std::sync::Arc;

use verum_vbc::{
    bytecode::{decode_instruction, encode_instruction, encode_instructions},
    instruction::{BinaryIntOp, Instruction, Reg},
    interpreter::{Interpreter, OBJECT_HEADER_SIZE},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    types::{FieldDescriptor, StringId, TypeDescriptor, TypeId, TypeKind, TypeParamDescriptor, TypeRef},
    validate::validate_module,
};

fn make_record_desc(
    module: &mut VbcModule,
    id: TypeId,
    name: &str,
    type_param_count: usize,
    field_count: usize,
) -> TypeDescriptor {
    let mut desc = TypeDescriptor {
        id,
        name: module.intern_string(name),
        kind: TypeKind::Record,
        ..Default::default()
    };
    for i in 0..type_param_count {
        desc.type_params.push(TypeParamDescriptor {
            name: module.intern_string(&format!("T{i}")),
            id: verum_vbc::types::TypeParamId(i as u16),
            ..Default::default()
        });
    }
    for i in 0..field_count {
        desc.fields.push(FieldDescriptor {
            name: module.intern_string(&format!("f{i}")),
            type_ref: TypeRef::Concrete(TypeId::INT),
            offset: (i * 8) as u32,
            ..Default::default()
        });
    }
    desc
}

fn build_module_with_fn(
    mut module: VbcModule,
    instructions: &[Instruction],
    reg_count: u16,
) -> VbcModule {
    let name: StringId = module.intern_string("main");
    let offset = module.bytecode.len() as u32;
    encode_instructions(instructions, &mut module.bytecode);
    let len = module.bytecode.len() as u32 - offset;
    let mut func = FunctionDescriptor::new(name);
    func.id = FunctionId(0);
    func.bytecode_offset = offset;
    func.bytecode_length = len;
    func.register_count = reg_count;
    module.functions.push(func);
    module.header.type_table_count = module.types.len() as u32;
    module.header.function_table_count = module.functions.len() as u32;
    module.header.constant_pool_count = module.constants.len() as u32;
    module.header.bytecode_size = module.bytecode.len() as u32;
    module
}

#[test]
fn newg_executes_following_sentinel_exactly_once_for_zero_one_and_many_type_args_and_wide_regs() {
    for (type_param_count, field_count, dst_reg, type_args) in [
        // 0 type args, 0-field marker record, narrow register
        (0usize, 0usize, Reg(2), vec![]),
        // 1 type arg, 3-field record (proves field_count is NOT derived from type_args.len() = 1)
        (1usize, 3usize, Reg(2), vec![Reg(1)]),
        // 3 type args, 2-field record, WIDE registers (>= 128)
        (3usize, 2usize, Reg(260), vec![Reg(130), Reg(200), Reg(259)]),
        // 2 type args, 5-field record, wide dst + mixed narrow/wide type args
        (2usize, 5usize, Reg(190), vec![Reg(1), Reg(189)]),
    ] {
        let mut module = VbcModule::new("newg_positive".to_string());
        let tid = TypeId(TypeId::FIRST_USER);
        let desc = make_record_desc(&mut module, tid, "Boxed", type_param_count, field_count);
        module.types.push(desc);

        // Verify raw wire encode/decode roundtrip matches exact byte boundary.
        let newg = Instruction::NewG {
            dst: dst_reg,
            type_id: tid.0,
            type_args: type_args.clone(),
        };
        let mut single_wire = Vec::new();
        encode_instruction(&newg, &mut single_wire);
        let mut cursor = 0;
        let decoded = decode_instruction(&single_wire, &mut cursor).expect("decode NewG");
        assert_eq!(cursor, single_wire.len());
        assert_eq!(decoded, newg);

        // Program:
        //   r0 = 40, r1 = 2
        //   NewG dst_reg, tid, type_args
        //   AddI r0 = r0 + r1        <-- sentinel instruction IMMEDIATELY after NewG!
        //   SetF/GetF every declared field 0..field_count and fold into r0
        //   Ret r0
        let mut instrs = vec![
            Instruction::LoadI { dst: Reg(0), value: 40 },
            Instruction::LoadI { dst: Reg(1), value: 2 },
            newg,
            Instruction::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(1),
            },
        ];
        let mut expected = 42i64;
        for idx in 0..field_count {
            let val = (idx as i64 + 1) * 10;
            instrs.push(Instruction::LoadI { dst: Reg(3), value: val });
            instrs.push(Instruction::SetF {
                obj: dst_reg,
                field_idx: idx as u32,
                value: Reg(3),
            });
            instrs.push(Instruction::GetF {
                dst: Reg(4),
                obj: dst_reg,
                field_idx: idx as u32,
            });
            instrs.push(Instruction::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(4),
            });
            expected += val;
        }
        instrs.push(Instruction::Ret { value: Reg(0) });

        let reg_count = dst_reg.0.max(261) + 1;
        let module = build_module_with_fn(module, &instrs, reg_count);
        let report = validate_module(&module);
        assert!(
            report.is_ok(),
            "valid NewG ({type_param_count} args, {field_count} fields) failed validation: {:?}",
            report.err()
        );

        let mut vm = Interpreter::new(Arc::new(module));
        let result = vm
            .execute_function(FunctionId(0))
            .expect("valid NewG must execute cleanly");
        assert_eq!(
            result.try_as_i64(),
            Some(expected),
            "sentinel following NewG must execute exactly once and fields must roundtrip"
        );

        // Verify exact allocated header layout matches `field_count.max(1) * 8`.
        let obj_val = vm.state.get_reg(dst_reg);
        let obj = vm
            .state
            .heap
            .get_object(obj_val.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
            .expect("NewG must publish a live heap object");
        assert_eq!(obj.header().type_id, tid);
        assert_eq!(
            obj.size() as usize,
            field_count.max(1) * std::mem::size_of::<verum_vbc::Value>()
        );
    }
}

#[test]
fn newg_negative_controls_reject_missing_type_text_wrong_arity_bad_kind_and_truncated_stream() {
    // 1. Missing type descriptor (no guessed 8-field fallback!)
    {
        let module = build_module_with_fn(
            VbcModule::new("missing_type".to_string()),
            &[
                Instruction::NewG {
                    dst: Reg(0),
                    type_id: TypeId::FIRST_USER + 77,
                    type_args: vec![],
                },
                Instruction::Ret { value: Reg(0) },
            ],
            2,
        );
        let err = validate_module(&module).expect_err("validator must reject undeclared NewG type_id");
        assert!(
            err.to_string().contains("NewG") || err.to_string().contains("type"),
            "unexpected validation error: {err}"
        );
        let mut vm = Interpreter::new(Arc::new(module));
        assert!(
            vm.execute_function(FunctionId(0)).is_err(),
            "interpreter must reject undeclared NewG type_id"
        );
    }

    // 2. TypeId::TEXT forbidden
    {
        let module = build_module_with_fn(
            VbcModule::new("text_type".to_string()),
            &[
                Instruction::NewG {
                    dst: Reg(0),
                    type_id: TypeId::TEXT.0,
                    type_args: vec![],
                },
                Instruction::Ret { value: Reg(0) },
            ],
            2,
        );
        let err = validate_module(&module).expect_err("validator must reject NewG(TypeId::TEXT)");
        assert!(err.to_string().contains("Text"), "unexpected error: {err}");
        let mut vm = Interpreter::new(Arc::new(module));
        assert!(
            vm.execute_function(FunctionId(0)).is_err(),
            "interpreter must reject NewG(TypeId::TEXT)"
        );
    }

    // 3. Type-argument arity mismatch (0 vs 1, 2 vs 1, 1 vs 0)
    for (declared_params, supplied_args) in [(1usize, 0usize), (1, 2), (0, 1)] {
        let mut module = VbcModule::new("bad_arity".to_string());
        let tid = TypeId(TypeId::FIRST_USER);
        let desc = make_record_desc(&mut module, tid, "ArityCheck", declared_params, 2);
        module.types.push(desc);
        let args = (0..supplied_args).map(|i| Reg(i as u16)).collect();
        let module = build_module_with_fn(
            module,
            &[
                Instruction::NewG {
                    dst: Reg(0),
                    type_id: tid.0,
                    type_args: args,
                },
                Instruction::Ret { value: Reg(0) },
            ],
            4,
        );
        let err = validate_module(&module).expect_err("validator must reject arity mismatch");
        assert!(
            err.to_string().contains("type-argument count"),
            "unexpected error for ({declared_params} vs {supplied_args}): {err}"
        );
        let mut vm = Interpreter::new(Arc::new(module));
        assert!(
            vm.execute_function(FunctionId(0)).is_err(),
            "interpreter must reject arity mismatch ({declared_params} vs {supplied_args})"
        );
    }

    // 4. Non-constructible TypeKind::Protocol rejected
    {
        let mut module = VbcModule::new("bad_kind".to_string());
        let tid = TypeId(TypeId::FIRST_USER);
        let mut desc = make_record_desc(&mut module, tid, "Proto", 0, 0);
        desc.kind = TypeKind::Protocol;
        module.types.push(desc);
        let module = build_module_with_fn(
            module,
            &[
                Instruction::NewG {
                    dst: Reg(0),
                    type_id: tid.0,
                    type_args: vec![],
                },
                Instruction::Ret { value: Reg(0) },
            ],
            2,
        );
        let err = validate_module(&module).expect_err("validator must reject Protocol kind");
        assert!(err.to_string().contains("constructible"), "unexpected error: {err}");
        let mut vm = Interpreter::new(Arc::new(module));
        assert!(vm.execute_function(FunctionId(0)).is_err());
    }

    // 5. Truncated wire stream rejected by decoder AND interpreter
    {
        let mut full = Vec::new();
        encode_instruction(
            &Instruction::NewG {
                dst: Reg(0),
                type_id: TypeId::FIRST_USER,
                type_args: vec![Reg(1), Reg(2)],
            },
            &mut full,
        );
        for cut in 1..full.len() {
            let truncated = &full[..cut];
            let mut offset = 0;
            assert!(
                decode_instruction(truncated, &mut offset).is_err(),
                "truncated NewG slice len={cut} must fail decode"
            );

            let mut module = VbcModule::new("truncated_newg".to_string());
            let tid = TypeId(TypeId::FIRST_USER);
            let desc = make_record_desc(&mut module, tid, "Pair", 2, 2);
            module.types.push(desc);
            let name = module.intern_string("main");
            module.bytecode.extend_from_slice(truncated);
            let mut func = FunctionDescriptor::new(name);
            func.id = FunctionId(0);
            func.bytecode_offset = 0;
            func.bytecode_length = truncated.len() as u32;
            func.register_count = 4;
            module.functions.push(func);
            let mut vm = Interpreter::new(Arc::new(module));
            assert!(
                vm.execute_function(FunctionId(0)).is_err(),
                "truncated NewG slice len={cut} must fail interpreter execution"
            );
        }
    }

    // 6. Field OOB on a 2-field NewG record rejected (proves exact size, not guessed 8)
    {
        let mut module = VbcModule::new("field_oob".to_string());
        let tid = TypeId(TypeId::FIRST_USER);
        let desc = make_record_desc(&mut module, tid, "TwoField", 1, 2);
        module.types.push(desc);
        let module = build_module_with_fn(
            module,
            &[
                Instruction::NewG {
                    dst: Reg(0),
                    type_id: tid.0,
                    type_args: vec![Reg(1)],
                },
                Instruction::GetF {
                    dst: Reg(2),
                    obj: Reg(0),
                    field_idx: 2,
                },
                Instruction::Ret { value: Reg(2) },
            ],
            4,
        );
        let mut vm = Interpreter::new(Arc::new(module));
        assert!(
            vm.execute_function(FunctionId(0)).is_err(),
            "GetF beyond declared 2 fields on NewG object must fail closed"
        );
    }
}
