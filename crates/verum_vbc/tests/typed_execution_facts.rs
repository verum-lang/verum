//! Verification tests for the non-cyclic `TypedExecutionFacts` boundary (Track 3).

use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, Reg, TypeId, VbcModule,
    bytecode::encode_instruction,
    module::ParamDescriptor,
    typed_facts::{
        FunctionExecutionFact, OwnershipFact, TypedExecutionFacts, TypedFactsError, ValueRep,
    },
};

fn sample_module() -> VbcModule {
    let mut module = VbcModule::new("typed_facts_sample".to_string());
    let name = module.intern_string("add_pair");
    let start = module.bytecode.len();
    encode_instruction(
        &Instruction::Mov {
            dst: Reg(2),
            src: Reg(0),
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut module.bytecode);
    let len = module.bytecode.len() - start;
    module.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name,
        params: vec![ParamDescriptor::default(), ParamDescriptor::default()].into(),
        register_count: 3,
        bytecode_offset: start as u32,
        bytecode_length: len as u32,
        ..Default::default()
    });
    module
}

#[test]
fn typed_execution_facts_round_trip_and_fail_closed_on_drift() {
    let module = sample_module();
    let digest = TypedExecutionFacts::function_bytecode_digest(&module, FunctionId(0)).unwrap();

    let mut facts = TypedExecutionFacts::new();
    facts
        .insert(FunctionExecutionFact {
            function_id: FunctionId(0),
            param_reps: vec![ValueRep::UnboxedI64, ValueRep::UnboxedI64].into(),
            param_ownership: vec![OwnershipFact::Borrowed, OwnershipFact::Borrowed].into(),
            return_rep: ValueRep::UnboxedI64,
            return_ownership: OwnershipFact::UniqueOwned,
            pure_no_alloc: true,
            may_throw: false,
            bytecode_digest: digest,
        })
        .unwrap();

    // Positive verification & deterministic binary wire round-trip.
    facts.verify_against(&module).unwrap();
    let wire = facts.to_bytes();
    let decoded = TypedExecutionFacts::from_bytes(&wire).unwrap();
    assert_eq!(decoded, facts);
    decoded.verify_against(&module).unwrap();

    // Negative control 1: tampered bytecode fails closed with BytecodeDigestMismatch.
    let mut mutated = module.clone();
    mutated.bytecode[0] ^= 0x01;
    assert!(matches!(
        decoded.verify_against(&mutated),
        Err(TypedFactsError::BytecodeDigestMismatch(FunctionId(0)))
    ));

    // Negative control 2: wrong parameter arity fails closed.
    let mut bad_arity = TypedExecutionFacts::new();
    bad_arity
        .insert(FunctionExecutionFact {
            function_id: FunctionId(0),
            param_reps: vec![ValueRep::UnboxedI64].into(),
            param_ownership: vec![OwnershipFact::Borrowed].into(),
            return_rep: ValueRep::HeapObject(TypeId::TEXT),
            return_ownership: OwnershipFact::Escaped,
            pure_no_alloc: false,
            may_throw: true,
            bytecode_digest: digest,
        })
        .unwrap();
    assert!(matches!(
        bad_arity.verify_against(&module),
        Err(TypedFactsError::ArityMismatch {
            function_id: FunctionId(0),
            expected: 2,
            actual: 1
        })
    ));

    // Negative control 3: unknown FunctionId fails closed.
    let mut unknown = TypedExecutionFacts::new();
    unknown
        .insert(FunctionExecutionFact {
            function_id: FunctionId(99),
            param_reps: vec![].into(),
            param_ownership: vec![].into(),
            return_rep: ValueRep::UnboxedBool,
            return_ownership: OwnershipFact::UniqueOwned,
            pure_no_alloc: true,
            may_throw: false,
            bytecode_digest: digest,
        })
        .unwrap();
    assert!(matches!(
        unknown.verify_against(&module),
        Err(TypedFactsError::FunctionNotFound(FunctionId(99)))
    ));

    // Negative control 4: mismatched param_reps vs param_ownership fails on insert.
    let mut mismatch = TypedExecutionFacts::new();
    assert!(matches!(
        mismatch.insert(FunctionExecutionFact {
            function_id: FunctionId(0),
            param_reps: vec![ValueRep::UnboxedI64, ValueRep::ByteSliceRef].into(),
            param_ownership: vec![OwnershipFact::Borrowed].into(),
            return_rep: ValueRep::TaggedValue,
            return_ownership: OwnershipFact::Shared,
            pure_no_alloc: false,
            may_throw: false,
            bytecode_digest: digest,
        }),
        Err(TypedFactsError::OwnershipLengthMismatch { .. })
    ));

    // Negative control 5: truncated / trailing wire bytes fail closed.
    assert!(matches!(
        TypedExecutionFacts::from_bytes(&wire[..wire.len() - 1]),
        Err(TypedFactsError::MalformedWire(_))
    ));
    let mut trailing = wire.clone();
    trailing.push(0xAA);
    assert!(matches!(
        TypedExecutionFacts::from_bytes(&trailing),
        Err(TypedFactsError::MalformedWire(_))
    ));
}
