//! Corrupt a prepared block after admission. Each failure must occur
//! before a shift, register read, allocator charge or visible write.
use super::*;
use crate::interpreter::transient::with_observer;

#[test]
fn observer_registers_and_retirements_belong_to_the_current_block() {
    with_observer(|state, id, accepted| {
        let slot = usize::from(id);
        let width = state.call_stack.parent().unwrap().reg_count;
        assert!(accepted(state));
        // A staged projection has written R4, but this block has no
        // replacement for it. A previous version is never a retirement.
        for reg in [Reg(4), Reg(width), Reg(WIDTH as u16), Reg(u16::MAX)] {
            state.transient.indexed_reads.graphs[slot].blocks[0]
                .drops
                .push(super::super::super::Retirement {
                    reg,
                    source: None,
                    float: false,
                });
            assert!(!accepted(state));
            state.transient.indexed_reads.graphs[slot].blocks[0]
                .drops
                .pop();
        }
        for reg in [Reg(width), Reg(WIDTH as u16), Reg(u16::MAX)] {
            let graph = &mut state.transient.indexed_reads.graphs[slot];
            let prior = graph.blocks[0].plan.outputs[0].0;
            graph.blocks[0].plan.outputs[0].0 = reg;
            assert!(!accepted(state));
            let plan = &mut state.transient.indexed_reads.graphs[slot].blocks[0].plan;
            plan.outputs[0].0 = prior;
            plan.values.push(ValueDef::Input(reg));
            assert!(!accepted(state));
            state.transient.indexed_reads.graphs[slot].blocks[0]
                .plan
                .values
                .pop();
        }
        assert!(accepted(state));
    });
}

#[test]
fn link_observers_consumes_a_slice_of_wire_resumes() {
    use crate::{
        FunctionDescriptor, FunctionId, Instruction as I, VbcModule, bytecode::encode_instruction,
        instruction::RegRange,
    };
    use verum_common::List;
    for length in [1, 3, METHOD_LIMIT, METHOD_LIMIT + 1] {
        let mut m = VbcModule::new("chain".into());
        let mut f = FunctionDescriptor::new(m.intern_string("apply"));
        f.id = FunctionId(0);
        f.register_count = 5;
        let method_id = m.intern_string("observe").0;
        let mut resumes = List::new();
        for _ in 0..length {
            encode_instruction(
                &I::GetE {
                    dst: Reg(2),
                    arr: Reg(0),
                    idx: Reg(1),
                },
                &mut m.bytecode,
            );
            encode_instruction(
                &I::CallM {
                    receiver: Reg(2),
                    dst: Reg(3),
                    method_id,
                    args: RegRange::default(),
                },
                &mut m.bytecode,
            );
            resumes.push(u16::try_from(m.bytecode.len()).unwrap());
        }
        encode_instruction(&I::Ret { value: Reg(3) }, &mut m.bytecode);
        f.bytecode_length = m.bytecode.len() as u32;
        m.add_function(f);
        m.header.function_table_count = 1;
        let mut cache = Cache::default();
        let linked = cache.link_observers(&m, FunctionId(0), 0, Reg(4), &resumes, None);
        assert_eq!(linked.is_some(), length <= METHOD_LIMIT);
        if let Some(index) = linked {
            let flow = &cache.graphs[usize::from(index)];
            assert_eq!(flow.blocks.len(), length);
            for (i, block) in flow.blocks.iter().enumerate() {
                let Exit::Method { next, .. } = block.exit else {
                    panic!("unlinked CallM");
                };
                assert_eq!(next.map(usize::from), (i + 1 < length).then_some(i + 1));
            }
        }
        resumes[0] -= 1;
        assert!(
            cache
                .link_observers(&m, FunctionId(0), 0, Reg(4), &resumes, None)
                .is_none()
        );
    }
}
