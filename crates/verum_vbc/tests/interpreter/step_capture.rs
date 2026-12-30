use super::{Function, I, Reg, VbcModule, last_use};
use crate::{bytecode::encode_instructions_with_fixup, instruction::CbgrSubOpcode};

fn observed(
    module: &VbcModule,
    caller: crate::FunctionId,
    producer: crate::FunctionId,
) -> (Reg, super::Consumption) {
    let caller = module.get_function(caller).unwrap();
    let body = super::Body::read_with(module, caller, super::Vocabulary::LastUse, None).unwrap();
    let result = body.steps[0].writes.unwrap();
    let usage = last_use(
        module, caller, module.get_function(producer).unwrap(),
        body.steps[1].pc, result, 1, 1,
    ).unwrap();
    assert!(!usage.foldable);
    assert!(usage.methods.last().is_some() && usage.methods.skip_edge.is_some());
    assert!(usage.cycle.is_some());
    (result, usage)
}

impl super::super::Cycle {
    // Probe only the independently decoded graph stage. Do not change the
    // actual return proof, install a window, or fabricate branch boundaries.
    pub(in crate::interpreter) fn method_projection_probe(
        state: &mut crate::interpreter::InterpreterState,
        producer: crate::FunctionId,
        expect_link: bool,
    ) -> verum_common::Maybe<super::super::ProjectionEdge> {
        let module = &state.module;
        let caller = state.call_stack.current()?.function;
        let (result, usage) = observed(module, caller, producer);
        let reads = &mut state.transient.indexed_reads;
        let mut attach = |resumes, skip_edge| {
            reads.link_method_projection(
                module,
                caller,
                usage.end,
                [result, usage.condition, usage.projection.unwrap()],
                super::super::MethodCycle {
                    scope: observed(module, caller, producer).1.cycle.unwrap(),
                    resumes,
                    skip_edge,
                },
            )
        };
        let resumes = usage.methods.resumes;
        let skip = usage.methods.skip_edge;
        let (from, to) = skip?;
        for (pcs, branch) in [
            ([resumes[0] + 1, 0], skip),
            ([resumes[0], resumes[0] + 1], skip),
            (resumes, Some((from + 1, to))),
            (resumes, Some((from, to - 1))),
            (resumes, None),
        ] {
            assert!(attach(pcs, branch).is_none());
        }
        let edge = attach(resumes, skip);
        assert_eq!(edge.is_some(), expect_link);
        edge
    }

    pub(in crate::interpreter) fn verify_method_capacity(
        module: &VbcModule,
        caller: crate::FunctionId,
        producer: crate::FunctionId,
    ) {
        use crate::interpreter::dispatch_table::handlers::scalar_run::ReadCache;
        let mut m = module.clone();
        let mut other = module.get_function(caller).unwrap().clone();
        let start = other.bytecode_offset as usize;
        let body = &module.bytecode[start..start + other.bytecode_length as usize];
        other.name = m.intern_string("independent");
        other.bytecode_offset = m.bytecode.len() as u32;
        m.bytecode.extend_from_slice(body);
        other.id = crate::FunctionId(m.functions.len() as u32);
        let second = m.add_function(other);
        m.finalize_header();
        let mut cache = ReadCache::default();
        let physical = |cache: &mut ReadCache, id| {
            let (result, usage) = observed(&m, id, producer);
            cache.link_observers(
                &m, id, u32::from(usage.methods.skip_edge.unwrap().0), result,
                &usage.methods.resumes[..1], usage.observer_header,
            )
        };
        for slot in 0..u8::MAX {
            assert_eq!(physical(&mut cache, caller), Some(slot));
        }
        // Reject after decoding a valid graph. Even 256 misses must leave
        // the first valid method proof and final physical slot available.
        let mut attach = |valid: bool| {
            let (result, usage) = observed(&m, caller, producer);
            let mut resumes = usage.methods.resumes;
            if !valid {
                resumes[0] += 1;
            }
            cache.link_method_projection(
                &m, caller, usage.end, [result, usage.condition, usage.projection.unwrap()],
                super::super::MethodCycle {
                    scope: usage.cycle.unwrap(),
                    resumes,
                    skip_edge: usage.methods.skip_edge,
                },
            )
        };
        for _ in 0..=u8::MAX {
            assert!(attach(false).is_none());
        }
        assert!(attach(true).is_some());
        assert_eq!(physical(&mut cache, second), Some(u8::MAX));
        assert_eq!(physical(&mut cache, second), None);
    }
}

#[test]
fn indexed_step_rejects_a_hidden_capture_prefix_before_arguments() {
    let mut module = VbcModule::new("capture".into());
    let mut caller = Function::new(module.intern_string("consume"));
    let producer = Function::new(module.intern_string("produce"));
    caller.register_count = 7;
    caller.params.resize_with(2, Default::default);
    let start = module.bytecode.len();
    let result = Reg(3);
    let body = [
        I::IsVar {
            dst: Reg(4),
            value: result,
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(4),
            offset: 3,
        },
        I::GetVariantData {
            dst: Reg(5),
            variant: result,
            field: 0,
        },
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefListElement as u8,
            operands: vec![6, 1, 5, 1],
        },
        I::Ret { value: Reg(5) },
    ];
    caller.bytecode_offset = start as u32;
    caller.bytecode_length = encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
    let accepted = |f: &Function| last_use(&module, f, &producer, 0, result, 1, 1).is_some();
    assert!(accepted(&caller));
    // With a closure environment and one explicit argument, captures live
    // in r0..r2 and the first argument is r3, despite params.len() == 2.
    caller.closure_capture_count = Some(3);
    assert!(!accepted(&caller));
    caller.closure_capture_count = Some(0);
    assert!(!accepted(&caller));
}

#[test]
fn a_wider_field_cannot_authorize_a_field_zero_projection() {
    let mut module = VbcModule::new("projection".into());
    let mut caller = Function::new(module.intern_string("consume"));
    let producer = Function::new(module.intern_string("produce"));
    caller.register_count = 4;
    let result = Reg(1);
    let body = |field| [
        I::IsVar { dst: Reg(2), value: result, tag: 0 },
        I::JmpIf { cond: Reg(2), offset: 1 },
        I::GetVariantData { dst: Reg(3), variant: result, field },
        I::Ret { value: Reg(3) },
    ];
    let projection = |m: &VbcModule, f: &Function| {
        last_use(m, f, &producer, 0, result, 1, 1).and_then(|plan| plan.projection)
    };
    caller.bytecode_length = encode_instructions_with_fixup(&body(0), &mut module.bytecode) as u32;
    assert_eq!(projection(&module, &caller), Some(Reg(3)));

    // Relocate the branch for a five-byte index before changing just its
    // top byte. The same jump still reaches the return instruction.
    module.bytecode.clear();
    caller.bytecode_length =
        encode_instructions_with_fixup(&body(1 << 28), &mut module.bytecode) as u32;
    let high = module.bytecode.len() - 3;
    assert_eq!(module.bytecode[high], 1);
    module.bytecode[high] = 0x10;
    assert_eq!(projection(&module, &caller), None);
}

#[test]
fn view_proof_decodes_all_and_only_canonical_span_operands() {
    use super::{Step, Vocabulary};
    use crate::instruction::MemSubOpcode::{BytesCmp, BytesFindByte};

    for (op, regs) in [
        (BytesFindByte, &[0, 1, 2, 3, 4][..]),
        (BytesCmp, &[0, 1, 2, 3, 4, 5, 6][..]),
    ] {
        let decode = |bytes: &[u8], width, kind| {
            let op = I::MemExtended {
                sub_op: op.to_byte(),
                operands: bytes.to_vec(),
            };
            Step::decode(0, 3 + bytes.len(), &op, width, kind)
        };
        let width = regs.len() as u16;
        let step = decode(regs, width, Vocabulary::Views).unwrap();
        assert_eq!(step.writes, Some(Reg(0)));
        assert!(!step.operand(Reg(0)));
        for src in 1..width {
            assert!(step.operand(Reg(src)));
        }
        for other in [
            Vocabulary::Ordinary,
            Vocabulary::Detached,
            Vocabulary::LastUse,
            Vocabulary::Iteration,
        ] {
            assert!(decode(regs, width, other).is_none());
        }
        // In particular, the last operands exceed a three-read instruction.
        assert!(decode(regs, width - 1, Vocabulary::Views).is_none());
        let short = &regs[..regs.len() - 1];
        assert!(decode(short, width, Vocabulary::Views).is_none());
        let mut extra = regs.to_vec();
        extra.push(0);
        assert!(decode(&extra, width, Vocabulary::Views).is_none());
        let mut wide = short.to_vec();
        wide.extend([0x80, 1]);
        assert!(decode(&wide, width, Vocabulary::Views).is_none());
        wide[short.len()] = 0x81;
        assert!(
            decode(&wide, 258, Vocabulary::Views)
                .unwrap()
                .operand(Reg(257))
        );
    }
    let unrelated = I::MemExtended {
        sub_op: 0xff,
        operands: vec![0, 1, 2, 3, 4],
    };
    assert!(Step::decode(0, 8, &unrelated, 5, Vocabulary::Views).is_none());
}
