//! T2169. Positional vectors can fill every u16 slot but must never wrap.
use verum_vbc::bytecode::{decode_instructions, encode_instruction};
use verum_vbc::instruction::{Instruction, Reg, RegRange};
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::mono::{
    BytecodeSpecializer, InstantiationGraph, InstantiationRequest, MonoPhaseError,
    MonomorphizationPhase, SourceLocation, SpecializationError, SubstitutionError,
    TypeSubstitution, discover_call_instantiations, record_concrete_instantiation,
};
use verum_vbc::types::{TypeId, TypeParamId, TypeRef};

const SLOTS: usize = u16::MAX as usize + 1;

fn args(count: usize) -> verum_common::List<TypeRef> {
    let mut types = vec![TypeRef::Concrete(TypeId::INT); count];
    types[count - 1] = TypeRef::Concrete(TypeId::TEXT);
    types.into()
}

#[test]
fn last_positional_argument_binds_without_overwriting_the_first() {
    let decl = FunctionDescriptor::default();
    let good = args(SLOTS);
    let table = TypeSubstitution::from_function(&decl, &good).unwrap();
    assert_eq!(table.len(), SLOTS);
    assert_eq!(table.get(TypeParamId(0)), good.first());
    assert_eq!(table.get(TypeParamId(u16::MAX)), good.last());
    let bad = args(SLOTS + 1);
    assert!(matches!(
        TypeSubstitution::from_function(&decl, &bad),
        Err(SubstitutionError::TooManyWitnesses { count }) if count == bad.len() as u64
    ));
    let mut graph = InstantiationGraph::new();
    record_concrete_instantiation(&mut graph, FunctionId(0), good.into(), 1).unwrap();
    assert_eq!(graph.len(), 1);
    // This must also precede the count budget or a cache hit.
    check_refusal(record_concrete_instantiation(
        &mut graph,
        FunctionId(0),
        bad.into(),
        1,
    ));
    assert_eq!(graph.len(), 1);
}

fn check_refusal<T>(outcome: Result<T, MonoPhaseError>) {
    assert!(matches!(outcome,
        Err(MonoPhaseError::Specialization(SpecializationError::TypeSubstitution(
            SubstitutionError::TooManyWitnesses { count }
        ))) if count == (SLOTS + 1) as u64
    ));
}

fn call(count: usize, sidecar: bool) -> Instruction {
    let type_args = args(count).into();
    if sidecar {
        Instruction::SetCallWitness { type_args }
    } else {
        Instruction::CallG {
            dst: Reg(0),
            func_id: 0,
            type_args,
            args: RegRange::new(Reg(0), 0),
        }
    }
}

#[test]
fn discovery_and_specialization_refuse_oversized_requests_before_resolution() {
    let module = VbcModule::new("test".into());
    let mut graph = InstantiationGraph::new();
    for sidecar in [false, true] {
        let mut instruction = call(SLOTS + 1, sidecar);
        if let Instruction::CallG { type_args, .. } | Instruction::SetCallWitness { type_args } =
            &mut instruction
        {
            type_args[SLOTS] = TypeRef::Generic(TypeParamId(0));
        }
        check_refusal(discover_call_instantiations(
            &module,
            &[instruction],
            0,
            &mut graph,
        ));
        assert!(graph.is_empty());
    }
    let subst = TypeSubstitution::empty();
    let mut specializer = BytecodeSpecializer::new(&module, &subst, &graph);
    let bad = args(SLOTS + 1);
    assert!(matches!(
        specializer.specialize(&FunctionDescriptor::default(), &bad),
        Err(SpecializationError::TypeSubstitution(
            SubstitutionError::TooManyWitnesses { .. }
        ))
    ));
    graph.record(InstantiationRequest::new(
        FunctionId(0),
        bad.into(),
        SourceLocation::default(),
    ));
    check_refusal(MonomorphizationPhase::new(Default::default()).execute(module, &graph));
}

#[test]
fn both_call_encodings_bound_the_count_before_reading_the_first_operand() {
    for sidecar in [false, true] {
        let mut bytes = vec![];
        encode_instruction(&call(SLOTS, sidecar), &mut bytes);
        assert_eq!(decode_instructions(&bytes).unwrap(), [call(SLOTS, sidecar)]);
        let mut module = VbcModule::new("test".into());
        let mut function = FunctionDescriptor::new(module.intern_string("main"));
        function.id = FunctionId(0);
        function.register_count = 1;
        encode_instruction(&call(SLOTS + 1, sidecar), &mut module.bytecode);
        let count = [0x81, 0x80, 0x04]; // unsigned LEB128 representation of 65,537
        let start = module
            .bytecode
            .windows(count.len())
            .position(|w| w == count)
            .unwrap();
        module.bytecode.truncate(start + count.len());
        let reason = decode_instructions(&module.bytecode)
            .unwrap_err()
            .to_string();
        assert!(
            reason.contains("65537") && reason.contains("65536"),
            "{reason}"
        );
        function.bytecode_length = module.bytecode.len() as u32;
        module.functions.push(function);
        module.header.function_table_count = 1;
        let mut vm = Interpreter::new(module.into());
        let reason = vm.execute_function(FunctionId(0)).unwrap_err().to_string();
        assert!(
            reason.contains("65537") && reason.contains("65536"),
            "{reason}"
        );
    }
}
