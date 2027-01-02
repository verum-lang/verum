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

mod propagation_oracle {
    use super::*;
    use verum_common::List;
    use verum_vbc::{
        instruction::{BinaryIntOp, RegRange},
        module::Constant,
        types::TypeRef,
    };

    const IMPURE: u8 = 1;
    const THROWS: u8 = 2;
    const NEW_LIST: u8 = 4;

    fn graph() -> (VbcModule, u32) {
        let mut module = VbcModule::new("propagation".into());
        let text = module.intern_string("literal");
        let literal = module.add_constant(Constant::String(text));
        (module, literal.0)
    }

    fn node(module: &mut VbcModule, literal: u32, flags: u8, calls: impl IntoIterator<Item = u32>) {
        let idx = module.functions.len() as u32;
        let mut desc = FunctionDescriptor::new(module.intern_string(&format!("f{idx}")));
        desc.id = FunctionId(idx);
        desc.register_count = 2;
        desc.return_type = TypeRef::Concrete(TypeId::INT);
        desc.bytecode_offset = module.bytecode.len() as u32;
        let mut emit = |op| {
            encode_instruction(&op, &mut module.bytecode);
        };
        emit(Instruction::LoadI {
            dst: Reg(0),
            value: 1,
        });
        if flags & IMPURE != 0 {
            emit(Instruction::LoadK {
                dst: Reg(1),
                const_id: literal,
            });
        }
        if flags & THROWS != 0 {
            emit(Instruction::BinaryI {
                op: BinaryIntOp::Div,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(0),
            });
        }
        if flags & NEW_LIST != 0 {
            emit(Instruction::NewList {
                dst: Reg(1),
                capacity_hint: 3,
            });
        }
        for func_id in calls {
            emit(Instruction::Call {
                dst: Reg(0),
                func_id,
                args: RegRange::new(Reg(0), 0),
            });
        }
        emit(Instruction::Ret { value: Reg(0) });
        desc.bytecode_length = module.bytecode.len() as u32 - desc.bytecode_offset;
        module.add_function(desc);
    }

    #[test]
    fn conservative_calls_and_bodies_leave_unrelated_nodes_unchanged() {
        let (mut module, literal) = graph();
        // 1 and 2 form a cycle. Each path contributes one restriction.
        // The edge to 2 is repeated on both sides of the call to 3.
        node(&mut module, literal, 0, [1]);
        node(&mut module, literal, 0, [2, 3, 2]);
        node(&mut module, literal, 0, [1, 4]);
        node(&mut module, literal, IMPURE, []);
        node(&mut module, literal, THROWS, []);
        node(&mut module, literal, 0, [6]);
        node(&mut module, literal, NEW_LIST, [10]);
        node(&mut module, literal, 0, [8]);
        node(&mut module, literal, 0, []);
        node(&mut module, literal, 0, [99]);
        node(&mut module, literal, 0, [10]);
        module.functions[8].is_generic = true;

        let facts = TypedExecutionFacts::derive_for_module(&module);
        assert_eq!(facts.len(), 10);
        assert!(facts.get(FunctionId(8)).is_none());
        for idx in [0, 1, 2, 3, 4, 5, 6, 7, 9, 10] {
            let fact = facts.get(FunctionId(idx)).unwrap();
            let expected = match idx {
                3 => (false, false),
                4 => (true, true),
                10 => (true, false),
                _ => (false, true),
            };
            assert_eq!((fact.pure_no_alloc, fact.may_throw), expected, "node {idx}");
        }

        // NewList already precludes both guarantees. The later call and
        // return still belong to the sealed bytecode.
        facts.verify_against(&module).unwrap();
        let body = &module.functions[6];
        let last = (body.bytecode_offset + body.bytecode_length - 1) as usize;
        module.bytecode[last] ^= 1;
        assert!(matches!(
            facts.verify_against(&module),
            Err(TypedFactsError::BytecodeDigestMismatch(FunctionId(6)))
        ));
    }

    fn check(module: &VbcModule, expected: &[u8]) {
        let facts = TypedExecutionFacts::derive_for_module(module);
        assert_eq!(facts.len(), expected.len());
        for (idx, &mask) in expected.iter().enumerate() {
            let fact = facts.get(FunctionId(idx as u32)).unwrap();
            assert_eq!(
                (fact.pure_no_alloc, fact.may_throw),
                (mask & IMPURE == 0, mask & THROWS != 0),
                "function {idx}"
            );
        }
    }

    #[test]
    fn all_three_node_call_graphs_and_all_restriction_states_match_reachability() {
        let (mut module, literal) = graph();
        let mut expected = List::new();
        // All 512 directed three-node graphs including self edges. Also
        // vary all 4^3 local states on a cycle that reaches a later leaf.
        let shapes = (0..512u16).map(|edges| (edges, (edges ^ (edges >> 3)) as u8 & 63));
        let states = (0..64u8).map(|bits| (0b000_101_010u16, bits));
        for (edges, bits) in shapes.chain(states) {
            let base = module.functions.len() as u32;
            let direct = [0u32, 3, 6].map(|shift| ((edges >> shift) & 7) as u8);
            let local = [0u32, 2, 4].map(|shift| (bits >> shift) & 3);
            // Warshall closure over the original adjacency matrix. A
            // function inherits all restrictions reachable along any path.
            let mut reach = direct;
            for via in 0..3 {
                reach[via] |= 1 << via;
                let through = reach[via];
                for row in &mut reach {
                    if *row & (1 << via) != 0 {
                        *row |= through;
                    }
                }
            }
            for i in 0..3 {
                let calls = (0u32..3)
                    .filter(|&j| direct[i] & (1 << j) != 0)
                    .map(|j| base + j);
                node(&mut module, literal, local[i], calls);
                let mut mask = 0;
                for (j, &restriction) in local.iter().enumerate() {
                    if reach[i] & (1 << j) != 0 {
                        mask |= restriction;
                    }
                }
                expected.push(mask);
            }
        }
        check(&module, &expected);
    }

    #[test]
    fn deep_forward_chain_inherits_both_restrictions_from_the_last_function() {
        const N: u32 = 4096;
        let (mut module, literal) = graph();
        for i in 0..N {
            let last = i + 1 == N;
            node(
                &mut module,
                literal,
                if last { IMPURE | THROWS } else { 0 },
                (!last).then_some(i + 1),
            );
        }
        check(&module, &List::from_elem(IMPURE | THROWS, N as usize));
    }

    #[test]
    fn completed_sibling_still_on_the_component_stack_receives_later_restrictions() {
        let (mut module, literal) = graph();
        node(&mut module, literal, 0, [1, 2, 3]);
        node(&mut module, literal, IMPURE, [0]);
        node(&mut module, literal, 0, [1]);
        node(&mut module, literal, THROWS, [2]);
        node(&mut module, literal, 0, [2]);
        check(&module, &[IMPURE | THROWS; 5]);
    }

    #[test]
    fn dense_dag_scans_all_edges_after_the_first_child_returns() {
        const N: u32 = 96;
        let (mut module, literal) = graph();
        for idx in 0..N {
            // The single restriction cannot saturate a node. All edges
            // are visited, including those to already closed children.
            let flags = if idx + 1 == N { THROWS } else { 0 };
            node(&mut module, literal, flags, idx + 1..N);
        }
        check(&module, &[THROWS; N as usize]);
    }

    #[test]
    fn invalid_targets_cannot_close_a_cycle_as_pure() {
        use verum_vbc::encoding::{encode_reg, encode_reg_range, encode_varint};
        use verum_vbc::instruction::Opcode;

        let (mut module, literal) = graph();
        node(&mut module, literal, 0, [1]);
        node(&mut module, literal, 0, [0, 2]);
        node(&mut module, literal, 0, []);
        node(&mut module, literal, 0, [u32::MAX]);
        node(&mut module, literal, 0, []);
        let start = module.bytecode.len();
        module.bytecode.push(Opcode::Call.to_byte());
        encode_reg(Reg(0), &mut module.bytecode);
        // Truncation to u32 would silently turn this into a call to 0.
        encode_varint(1u64 << 32, &mut module.bytecode);
        encode_reg_range(RegRange::new(Reg(0), 0), &mut module.bytecode);
        module.functions[2].bytecode_offset = start as u32;
        module.functions[2].bytecode_length = (module.bytecode.len() - start) as u32;
        let both = IMPURE | THROWS;
        let expected = [both, both, both, both, 0];
        check(&module, &expected);
        // The same body also has to stop on an incomplete target varint.
        module.functions[2].bytecode_length = 3;
        check(&module, &expected);

        // A descriptor with an invalid extent is omitted. Its callers
        // retain their conservative result, including the earlier back edge.
        module.functions[2].bytecode_offset = u32::MAX;
        module.functions[2].bytecode_length = u32::MAX;
        let facts = TypedExecutionFacts::derive_for_module(&module);
        assert!(facts.get(FunctionId(2)).is_none());
        for id in [0, 1] {
            let fact = facts.get(FunctionId(id)).unwrap();
            assert!(!fact.pure_no_alloc && fact.may_throw);
        }
        facts.verify_against(&module).unwrap();
    }
}
