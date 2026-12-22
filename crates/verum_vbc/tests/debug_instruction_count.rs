//! Debug observations have a guest-resettable origin and an independent host budget.
use verum_common::Shared;
use verum_vbc::{
    FunctionId, Instruction, VbcModule,
    bytecode::encode_instruction,
    instruction::{Reg, RegRange, SysSubOpcode},
    interpreter::{Interpreter, InterpreterError},
    module::FunctionDescriptor,
    types::{TypeId, TypeRef},
};

const READ: SysSubOpcode = SysSubOpcode::DebugInstructionCount;
const RESET: SysSubOpcode = SysSubOpcode::DebugResetInstructionCount;

fn operation(op: SysSubOpcode, bytes: &[u8]) -> Instruction {
    Instruction::SysExtended {
        sub_op: op.to_byte(),
        operands: bytes.into(),
    }
}

fn function(m: &mut VbcModule, name: &str, ty: TypeId, instructions: &[Instruction]) -> FunctionId {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(m.functions.len() as u32);
    f.return_type = TypeRef::Concrete(ty);
    f.register_count = 130;
    f.bytecode_offset = m.bytecode.len() as u32;
    for op in instructions {
        encode_instruction(op, &mut m.bytecode);
    }
    f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
    m.header.function_table_count = f.id.0 + 1;
    m.add_function(f)
}

fn call(id: FunctionId) -> Instruction {
    Instruction::Call {
        dst: Reg(0),
        func_id: id.0,
        args: RegRange::new(Reg(0), 0),
    }
}

#[test]
fn a_nested_reset_moves_only_the_observation_origin() {
    let mut m = VbcModule::new("observations".into());
    let read = operation(READ, &[0x80, 129]);
    let reset = operation(RESET, &[0]);
    assert_eq!(
        read.intrinsic_result_type(),
        Some((Reg(129), TypeRef::Concrete(TypeId::U64)))
    );
    assert_eq!(
        reset.intrinsic_result_type(),
        Some((Reg(0), TypeRef::Concrete(TypeId::UNIT)))
    );
    let clear = function(
        &mut m,
        "clear",
        TypeId::UNIT,
        &[reset, Instruction::Ret { value: Reg(0) }],
    );
    let sample = function(
        &mut m,
        "sample",
        TypeId::U64,
        &[read.clone(), Instruction::Ret { value: Reg(129) }],
    );
    let outer = function(
        &mut m,
        "outer",
        TypeId::U64,
        &[
            Instruction::Nop,
            call(clear),
            read,
            Instruction::Ret { value: Reg(129) },
        ],
    );
    let shared = Shared::new(m).into_arc();
    let mut vm = Interpreter::try_new_validated(shared.clone()).unwrap();
    // Nop, Call, Reset | Ret, Read, Ret. The reset itself precedes the new origin.
    assert_eq!(vm.execute_function(outer).unwrap().try_as_i64(), Some(2));
    assert_eq!(vm.state.global_instruction_count, 6);
    assert_eq!(vm.execute_function(sample).unwrap().try_as_i64(), Some(4));
    let mut other = Interpreter::new(shared);
    assert_eq!(
        other.execute_function(sample).unwrap().try_as_i64(),
        Some(1)
    );
    assert!(vm.execute_function(clear).unwrap().is_unit());
    vm.reset();
    assert_eq!(vm.execute_function(sample).unwrap().try_as_i64(), Some(1));

    vm.reset();
    vm.state.config.max_instructions = 4;
    assert!(matches!(
        vm.execute_function(outer),
        Err(InterpreterError::InstructionLimitExceeded { count: 5, limit: 4 })
    ));
    assert_eq!(vm.state.global_instruction_count, 5);
}

#[test]
fn reads_preserve_the_full_unsigned_word() {
    let mut m = VbcModule::new("wide".into());
    let sample = function(
        &mut m,
        "sample",
        TypeId::U64,
        &[operation(READ, &[0]), Instruction::Ret { value: Reg(0) }],
    );
    let mut vm = Interpreter::new(Shared::new(m).into_arc());
    vm.state.config.max_instructions = 0;
    let start = (1_u64 << 63) + 371;
    vm.state.global_instruction_count = start;
    assert_eq!(
        vm.execute_function(sample).unwrap().try_as_i64().unwrap() as u64,
        start + 1
    );
}

#[test]
fn malformed_or_old_counter_instructions_fail_in_validation_and_dispatch() {
    for (op, ty) in [(READ, TypeId::U64), (RESET, TypeId::UNIT)] {
        for payload in [&[][..], &[0x80], &[0, 1], &[0x80, 1], &[0x80, 130], &[0]] {
            let mut m = VbcModule::new("invalid".into());
            let probe = function(
                &mut m,
                "probe",
                ty,
                &[operation(op, payload), Instruction::Ret { value: Reg(0) }],
            );
            if payload == [0] {
                verum_vbc::validate::validate_module(&m)
                    .expect("valid encoding in the current version");
                m.header.version_minor = verum_vbc::format::INSTRUCTION_COUNTER_VERSION - 1;
            }
            assert!(
                verum_vbc::validate::validate_module(&m).is_err(),
                "{op:?} {payload:?}"
            );
            let mut vm = Interpreter::new(Shared::new(m).into_arc());
            assert!(
                matches!(
                    vm.execute_function(probe),
                    Err(InterpreterError::InvalidBytecode { .. }
                        | InterpreterError::InvalidOperand { .. })
                ),
                "{op:?} {payload:?}"
            );
        }
    }
}

#[cfg(feature = "codegen")]
#[test]
fn source_and_serialized_code_use_the_same_counter_abi() {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    let compile = |source: &str| {
        let ast = Parser::new(source).parse_module().unwrap();
        VbcCodegen::with_config(CodegenConfig::new("counter")).compile_module(&ast)
    };
    let source = compile(
        r#"
        module counter;
        fn read_count() -> U64 { @vbc(DEBUG_INSTRUCTION_COUNT) }
        fn clear() -> Unit { @vbc(DEBUG_RESET_INSTRUCTION_COUNT) }
        public fn sample() -> U64 { clear(); read_count() }
    "#,
    )
    .unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for m in [source, wire] {
        let id = m.find_function_by_name("counter.sample").unwrap();
        let mut vm = Interpreter::try_new_validated(Shared::new(m).into_arc()).unwrap();
        let first = vm.execute_function(id).unwrap().try_as_i64().unwrap();
        assert!(first > 0);
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(first));
    }
    for invalid in [
        r#"@intrinsic("DEBUG_INSTRUCTION_COUNT") fn wrong() -> Bool;"#,
        r#"@intrinsic("DEBUG_INSTRUCTION_COUNT") fn wrong(value: Int) -> U64;"#,
        r#"@intrinsic("DEBUG_RESET_INSTRUCTION_COUNT") fn wrong() -> Int;"#,
        r#"@intrinsic("DEBUG_RESET_INSTRUCTION_COUNT") fn wrong(value: Int) -> Unit;"#,
    ] {
        assert!(compile(invalid).is_err(), "{invalid}");
    }
}
