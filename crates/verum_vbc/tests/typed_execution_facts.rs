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

fn module_with_helper(op: verum_vbc::instruction::BinaryIntOp) -> VbcModule {
    use verum_vbc::instruction::RegRange;
    use verum_vbc::types::TypeRef;

    let mut module = VbcModule::new("vbtf_roundtrip".to_string());
    // Add 8 dead functions before live helper/main so cache_prune shifts IDs.
    for i in 0..8 {
        let name = module.intern_string(&format!("dead_{i}"));
        let start = module.bytecode.len() as u32;
        encode_instruction(&Instruction::LoadI { dst: Reg(0), value: i }, &mut module.bytecode);
        encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut module.bytecode);
        let len = module.bytecode.len() as u32 - start;
        let mut d = FunctionDescriptor::new(name);
        d.id = FunctionId(i as u32);
        d.register_count = 1;
        d.bytecode_offset = start;
        d.bytecode_length = len;
        d.return_type = TypeRef::Concrete(TypeId::INT);
        module.add_function(d);
    }

    let helper_name = module.intern_string("add_one");
    let h_start = module.bytecode.len() as u32;
    encode_instruction(&Instruction::LoadI { dst: Reg(1), value: 1 }, &mut module.bytecode);
    encode_instruction(
        &Instruction::BinaryI {
            op,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut module.bytecode);
    let h_len = module.bytecode.len() as u32 - h_start;
    let mut h_desc = FunctionDescriptor::new(helper_name);
    h_desc.id = FunctionId(8);
    h_desc.params.push(ParamDescriptor {
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    h_desc.return_type = TypeRef::Concrete(TypeId::INT);
    h_desc.register_count = 3;
    h_desc.bytecode_offset = h_start;
    h_desc.bytecode_length = h_len;
    module.add_function(h_desc);

    let main_name = module.intern_string("main");
    let m_start = module.bytecode.len() as u32;
    encode_instruction(&Instruction::LoadI { dst: Reg(0), value: 41 }, &mut module.bytecode);
    encode_instruction(
        &Instruction::Call {
            dst: Reg(1),
            func_id: 8,
            args: RegRange { start: Reg(0), count: 1 },
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(1) }, &mut module.bytecode);
    let m_len = module.bytecode.len() as u32 - m_start;
    let mut m_desc = FunctionDescriptor::new(main_name);
    m_desc.id = FunctionId(9);
    m_desc.return_type = TypeRef::Concrete(TypeId::INT);
    m_desc.register_count = 2;
    m_desc.bytecode_offset = m_start;
    m_desc.bytecode_length = m_len;
    module.add_function(m_desc);

    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    module
}

#[test]
fn module_derives_serializes_roundtrips_and_prunes_typed_facts_fail_closed() {
    use verum_vbc::cache_prune::prune_for_interpreter_cache_with_stats;
    use verum_vbc::deserialize::deserialize_module;
    use verum_vbc::instruction::BinaryIntOp;
    use verum_vbc::interpreter::InterpreterImage;
    use verum_vbc::serialize::{serialize_interpreter_cache, serialize_module};

    let module = module_with_helper(BinaryIntOp::Add);
    let h_start = module.get_function(FunctionId(8)).unwrap().bytecode_offset;
    assert_eq!(module.typed_facts.len(), 10);
    let helper_fact = module.typed_facts.get(FunctionId(8)).unwrap();
    assert!(helper_fact.pure_no_alloc);
    assert!(!helper_fact.may_throw);
    assert_eq!(helper_fact.param_reps.as_slice(), &[ValueRep::UnboxedI64]);
    assert_eq!(helper_fact.return_rep, ValueRep::UnboxedI64);
    let main_fact = module.typed_facts.get(FunctionId(9)).unwrap();
    assert!(main_fact.pure_no_alloc);
    assert!(!main_fact.may_throw);

    // Wire round-trip via serialize_module -> deserialize_module (empty declaration_type_bindings).
    let wire = serialize_module(&module).expect("serialize with VBTF");
    let decoded = deserialize_module(&wire).expect("deserialize with VBTF");
    assert_eq!(decoded.typed_facts, module.typed_facts);

    // Round-trip through VEX1 cache & strict InterpreterImage::decode_cache.
    let vex1 = serialize_interpreter_cache(&mut decoded.clone()).expect("VEX1 serialize");
    let img = InterpreterImage::decode_cache(&vex1).expect("strict VEX1 decode with VBTF");
    assert_eq!(img.module().typed_facts, module.typed_facts);

    // Prune dead functions and confirm typed_facts are remapped + re-sealed cleanly.
    let (mut pruned, stats) =
        prune_for_interpreter_cache_with_stats(&decoded, 4).expect("prune with VBTF");
    assert_eq!(stats.functions_after, 2);
    assert_eq!(pruned.typed_facts.len(), 2);
    pruned.typed_facts.verify_against(&pruned).unwrap();
    let pruned_vex1 = serialize_interpreter_cache(&mut pruned).expect("pruned VEX1");
    let pruned_img = InterpreterImage::decode_cache(&pruned_vex1).expect("decode pruned VEX1");
    assert_eq!(pruned_img.module().typed_facts.len(), 2);

    // Fail-closed negative control: corrupting a VBTF digest fails strict validation.
    let mut bad = decoded.clone();
    bad.bytecode[h_start as usize] ^= 0xFF;
    // Direct validation rejects drifted digest.
    assert!(verum_vbc::validate::validate_module(&bad).is_err());
    // And serialized VEX1 with tampered typed_facts fails decode_cache.
    let mut tampered = decoded;
    let mut bad_facts = TypedExecutionFacts::new();
    let mut f = helper_fact.clone();
    f.bytecode_digest[0] ^= 0x55;
    bad_facts.insert(f).unwrap();
    tampered.typed_facts = bad_facts;
    let bad_vex1 = serialize_interpreter_cache(&mut tampered).expect("serialize tampered");
    assert!(InterpreterImage::decode_cache(&bad_vex1).is_err());
}

#[test]
fn prune_rejects_stale_bindings_in_retained_and_discarded_functions() {
    use verum_vbc::cache_prune::prune_for_interpreter_cache_with_stats;
    use verum_vbc::instruction::BinaryIntOp;

    let source = module_with_helper(BinaryIntOp::Add);
    for stale in [FunctionId(8), FunctionId(0)] {
        let mut module = source.clone();
        let mut table = TypedExecutionFacts::new();
        for desc in &module.functions {
            let mut fact = source.typed_facts.get(desc.id).unwrap().clone();
            if desc.id == stale {
                fact.bytecode_digest[0] ^= 1;
            }
            table.insert(fact).unwrap();
        }
        module.typed_facts = table;
        assert!(matches!(
            module.typed_facts.verify_against(&module),
            Err(TypedFactsError::BytecodeDigestMismatch(id)) if id == stale
        ));
        assert!(prune_for_interpreter_cache_with_stats(&module, 4).is_none());
    }
}

#[test]
fn prune_rejects_changed_helper_until_rederived_and_preserves_caller_facts() {
    use verum_vbc::cache_prune::prune_for_interpreter_cache_with_stats;
    use verum_vbc::instruction::BinaryIntOp;
    use verum_vbc::interpreter::InterpreterImage;
    use verum_vbc::serialize::serialize_interpreter_cache;

    let mut changed = module_with_helper(BinaryIntOp::Div);
    let fresh = changed.typed_facts.clone();
    changed.typed_facts = module_with_helper(BinaryIntOp::Add).typed_facts;
    // The caller still has the same code and callee ID. Its transitive
    // may_throw fact depends on the changed callee, not its own digest.
    let caller = FunctionId(9);
    let before = changed.typed_facts.get(caller).unwrap();
    let after = fresh.get(caller).unwrap();
    assert_eq!(before.bytecode_digest, after.bytecode_digest);
    assert!(!before.may_throw && after.may_throw);
    assert!(matches!(
        changed.typed_facts.verify_against(&changed),
        Err(TypedFactsError::BytecodeDigestMismatch(FunctionId(8)))
    ));
    assert!(prune_for_interpreter_cache_with_stats(&changed, 4).is_none());

    changed.typed_facts = fresh;
    let (mut pruned, stats) = prune_for_interpreter_cache_with_stats(&changed, 4).unwrap();
    assert_eq!(stats.functions_after, 2);
    let bytes = serialize_interpreter_cache(&mut pruned).unwrap();
    let image = InterpreterImage::decode_cache(&bytes).unwrap();
    let facts = &image.module().typed_facts;
    assert_eq!(facts.len(), 2);
    for id in [FunctionId(0), FunctionId(1)] {
        assert!(facts.get(id).unwrap().may_throw);
    }
    assert_eq!(facts, &TypedExecutionFacts::derive_for_module(image.module()));
}
