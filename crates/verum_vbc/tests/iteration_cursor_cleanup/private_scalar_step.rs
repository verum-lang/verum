//! A private step requires both a fresh scalar producer and a closed consumer.
//! Exercise the same linked protocol as cursor cleanup, even without a census.
use super::compile_walk;
use crate::{
    bytecode::{decode_relocatable, encode_instruction, encode_instructions_with_fixup},
    deserialize::deserialize_module_validated,
    instruction::{Instruction as I, Reg},
    iteration_step::{StepRefusal, private_scalar_step},
    module::{FunctionId, VbcModule},
    serialize::serialize_module,
};
use verum_common::{List, Maybe};

#[derive(Clone, Copy)]
struct Site {
    caller: FunctionId,
    call: usize,
    producer: FunctionId,
    result: Reg,
}

impl Site {
    fn check(self, m: &VbcModule) -> Maybe<(usize, usize, Reg)> {
        private_scalar_step(m, self.caller, self.call, self.producer)
            .ok()
            .map(|p| (p.none_branch, p.projection, p.result))
    }

    fn accept(self, m: &VbcModule) {
        assert_eq!(
            self.check(m),
            Some((self.call + 2, self.call + 3, self.result))
        );
    }
}

fn body(m: &VbcModule, id: FunctionId) -> List<I> {
    let f = m.get_function(id).unwrap();
    let bytes = &m.bytecode[f.bytecode_offset as usize..][..f.bytecode_length as usize];
    decode_relocatable(bytes).unwrap().into()
}

// Keep both representations consistent except in the explicit divergence tests.
fn replace(m: &mut VbcModule, id: FunctionId, code: &[I]) {
    let start = m.bytecode.len();
    let len = encode_instructions_with_fixup(code, &mut m.bytecode);
    let f = m.get_function_mut(id).unwrap();
    f.bytecode_offset = start as u32;
    f.bytecode_length = len as u32;
    f.instructions = Some(code.to_vec());
}

fn linked() -> (VbcModule, Site) {
    let (cg, m) = compile_walk(false);
    let caller = m.find_function_by_name("caller.walk").unwrap();
    let f = &cg.functions[caller.0 as usize];
    let step = cg.cursor_sites[&f.descriptor.id].sites[0].step;
    let producer = FunctionId(
        cg.functions
            .iter()
            .position(|f| f.descriptor.id == step)
            .unwrap() as u32,
    );
    let (call, result) = body(&m, caller)
        .iter()
        .enumerate()
        .find_map(|(i, op)| match op {
            I::CallM { dst, .. } => Some((i, *dst)),
            _ => None,
        })
        .unwrap();
    (
        m,
        Site {
            caller,
            call,
            producer,
            result,
        },
    )
}

#[test]
fn accepts_linked_and_wire_only_steps_with_exact_ordinals() {
    let (m, s) = linked();
    s.accept(&m);
    let wire = deserialize_module_validated(&serialize_module(&m).unwrap()).unwrap();
    s.accept(&wire);
    for call in [0, s.call - 1, s.call + 1, usize::MAX] {
        assert!(Site { call, ..s }.check(&wire).is_none());
    }
    for producer in [s.caller, FunctionId(u32::MAX)] {
        assert!(Site { producer, ..s }.check(&wire).is_none());
    }
    assert!(
        Site {
            caller: FunctionId(u32::MAX),
            ..s
        }
        .check(&wire)
        .is_none()
    );
}

#[test]
fn replays_the_bound_producer_and_every_return() {
    let (mut m, s) = linked();
    s.accept(&m);
    let mut other = m.get_function(s.producer).unwrap().clone();
    other.id = FunctionId(m.functions.len() as u32);
    let producer = m.add_function(other);
    assert!(Site { producer, ..s }.check(&m).is_none());

    let (mut m, s) = linked();
    let code = body(&m, s.producer);
    let set = code
        .iter()
        .position(|op| matches!(op, I::SetVariantData { .. }))
        .unwrap();
    let I::SetVariantData { variant, .. } = code[set] else {
        unreachable!()
    };
    // Remove the payload write on just the nonempty path, then expose the
    // shell to an address-producing instruction before returning it.
    for op in [
        I::Nop,
        I::Ref {
            dst: Reg(1),
            src: variant,
        },
    ] {
        let mut broken = code.clone();
        broken[set] = op;
        replace(&mut m, s.producer, &broken);
        assert!(s.check(&m).is_none());
    }
    replace(&mut m, s.producer, &code);
    s.accept(&m);
    m.get_function_mut(s.producer).unwrap().source_receiver = None;
    assert!(s.check(&m).is_none());
}

#[test]
fn stale_ir_or_damaged_wire_on_either_side_is_not_evidence() {
    let (mut m, s) = linked();
    for id in [s.caller, s.producer] {
        let code = body(&m, id);
        replace(&mut m, id, &code);
        s.accept(&m);
        // Only the IR changes. Both encodings are otherwise valid.
        m.get_function_mut(id)
            .unwrap()
            .instructions
            .as_mut()
            .unwrap()
            .push(I::Nop);
        assert!(s.check(&m).is_none());
        m.get_function_mut(id).unwrap().instructions = None;
        s.accept(&m);
        let f = m.get_function_mut(id).unwrap();
        let len = f.bytecode_length;
        f.bytecode_length = 1;
        assert!(s.check(&m).is_none());
        m.get_function_mut(id).unwrap().bytecode_length = u32::MAX;
        assert!(s.check(&m).is_none());
        m.get_function_mut(id).unwrap().bytecode_length = len;
    }
}

struct Loop {
    module: VbcModule,
    site: Site,
    code: List<I>,
    flag: Reg,
    scratch: Reg,
}

impl Loop {
    // Preserve the linked conversion, receiver binding, selector, and both
    // consumers. Add a branch on each path before a back edge or redefinition.
    fn new() -> Self {
        let (mut module, mut site) = linked();
        let original = body(&module, site.caller);
        let a = site.call;
        let I::JmpIf { cond, offset } = original[a + 2] else {
            unreachable!()
        };
        let cleanup = original[(a + 2).checked_add_signed(offset as isize).unwrap()].clone();
        let f = module.get_function_mut(site.caller).unwrap();
        let flag = Reg(f.register_count);
        let scratch = Reg(flag.0 + 1);
        f.register_count += 2;

        let mut code = List::from(original.as_slice()[..a - 1].to_vec());
        code.extend([I::LoadTrue { dst: flag }, I::Nop, I::Nop]);
        site.call = code.len() + 1;
        code.extend_from_slice(&original.as_slice()[a - 1..=a + 1]);
        code.extend([
            I::JmpIf { cond, offset: 8 }, // +2  None -> +10
            original[a + 3].clone(),      // +3  Some
            I::Nop,
            I::JmpNot {
                cond: flag,
                offset: 3,
            },
            I::Nop,
            I::Jmp { offset: 2 },
            I::Nop,
            I::Jmp { offset: -10 }, // +9  restart at the binder
            cleanup,                // +10 None
            I::Nop,
            I::JmpNot {
                cond: flag,
                offset: 3,
            },
            I::Nop,
            I::Jmp { offset: 2 },
            I::Nop,
            I::Nop,
            I::LoadI {
                dst: site.result,
                value: 0,
            }, // +17 kill
            I::Ret { value: site.result },
        ]);
        replace(&mut module, site.caller, &code);
        site.accept(&module);
        Self {
            module,
            site,
            code,
            flag,
            scratch,
        }
    }

    fn reject(&mut self, delta: isize, op: I) {
        let mut edited = self.code.clone();
        edited[self.site.call.checked_add_signed(delta).unwrap()] = op;
        replace(&mut self.module, self.site.caller, &edited);
        assert!(self.site.check(&self.module).is_none(), "at call {delta:+}");
    }
}

#[test]
fn a_loop_can_repeat_and_a_dead_slot_can_reach_return() {
    let mut f = Loop::new();
    let a = f.site.call;
    f.code[a + 17] = I::LoadI {
        dst: f.scratch,
        value: 0,
    };
    f.code[a + 18] = I::Ret { value: f.scratch };
    replace(&mut f.module, f.site.caller, &f.code);
    f.site.accept(&f.module);
}

#[test]
fn indexed_step_reads_both_sources_and_preserves_the_receiver_loan() {
    use crate::instruction::CbgrSubOpcode;
    let mut f = Loop::new();
    let a = f.site.call;
    let result = f.site.result.0 as u8;
    let list = u8::from(result == 0);
    let index = f.flag.0 as u8;
    let dst = f.scratch.0 as u8;
    assert!(dst < 127);
    let element = |operands| I::CbgrExtended {
        sub_op: CbgrSubOpcode::RefListElement as u8,
        operands,
    };
    for access in [None, Some(1), Some(2)] {
        let mut operands = vec![dst, list, index];
        operands.extend(access);
        f.code[a + 4] = element(operands);
        replace(&mut f.module, f.site.caller, &f.code);
        f.site.accept(&f.module);
    }
    // The element borrows the list, even on a previous loop turn.
    f.reject(-2, element(vec![dst, result, index]));
    for at in [4, 11] {
        for operands in [
            vec![dst, result, index],
            vec![result, list, result],
            vec![dst, list, index, 0],
            vec![dst, list, index, 1, 2],
            vec![dst, list, 128, index],
            vec![dst, list, 128],
            vec![dst, list, dst + 1],
            vec![dst + 1, list, index],
        ] {
            f.reject(at, element(operands));
        }
    }
}

#[test]
fn indexed_step_witness_is_paired_and_never_proves_implicit_operands() {
    let mut f = Loop::new();
    let s = f.site;
    let a = s.call;
    let witness = I::SetCallWitness {
        type_args: vec![crate::TypeRef::Concrete(crate::TypeId::INT)],
    };
    let mut method = f.code[a].clone();
    let I::CallM { dst, .. } = &mut method else {
        unreachable!()
    };
    *dst = f.scratch;
    // A complete pair before publication is allowed. Entering its second
    // instruction via a different edge would change the evidence in force.
    f.code[a - 3] = witness.clone();
    f.code[a - 2] = method.clone();
    replace(&mut f.module, s.caller, &f.code);
    s.accept(&f.module);
    f.reject(-2, I::Nop);
    f.reject(-3, I::SetCallWitness { type_args: vec![] });
    f.reject(9, I::Jmp { offset: -11 });
    f.reject(
        9,
        I::TryBegin {
            handler_offset: -11,
        },
    );
    f.code[a + 13] = witness;
    f.code[a + 14] = method;
    replace(&mut f.module, s.caller, &f.code);
    assert!(matches!(
        private_scalar_step(&f.module, s.caller, a, s.producer),
        Err(StepRefusal::ImplicitCallOperands(at)) if at.ordinal == a + 14
    ));
}

#[test]
fn only_the_taken_none_edge_consumes_a_step_at_a_shared_exit() {
    let mut f = Loop::new();
    for target in [0, 1, 2, 3] {
        f.reject(
            -2,
            I::JmpIf {
                cond: f.flag,
                offset: target + 2,
            },
        );
    }
    // A break can reach the same cursor cleanup without creating a result.
    // The proof must still point to the branch rather than the shared target.
    f.code[f.site.call - 2] = I::JmpIf {
        cond: f.flag,
        offset: 12,
    };
    replace(&mut f.module, f.site.caller, &f.code);
    f.site.accept(&f.module);
    f.reject(
        11,
        I::Ret {
            value: f.site.result,
        },
    );
}

#[test]
fn checks_old_slot_reads_on_all_successors_until_a_definite_overwrite() {
    let mut f = Loop::new();
    let src = f.site.result;
    for delta in [4, 6, 8, 11, 13, 15, 16] {
        f.reject(
            delta,
            I::Mov {
                dst: f.scratch,
                src,
            },
        );
    }
    // Writing the result does not kill its value before the inputs are read.
    f.reject(17, I::Mov { dst: src, src });
    // One predecessor reaches the return without passing the kill.
    f.reject(
        16,
        I::JmpIf {
            cond: f.flag,
            offset: 2,
        },
    );
}

#[test]
fn cannot_borrow_the_slot_or_leave_an_address_live_across_the_step() {
    let mut f = Loop::new();
    let src = f.site.result;
    let dst = f.scratch;
    for delta in [-2, 4, 11] {
        for op in [
            I::Ref { dst, src },
            I::RefMut { dst, src },
            I::RefLocal { dst, src },
        ] {
            f.reject(delta, op);
        }
    }
}

#[test]
fn handler_edges_cannot_bypass_the_producer_or_observe_the_old_slot() {
    let mut f = Loop::new();
    let a = f.site.call;
    f.code[a - 2] = I::TryBegin { handler_offset: 21 };
    f.code[a + 11] = I::TryEnd;
    f.code.push(I::RethrowException);
    replace(&mut f.module, f.site.caller, &f.code);
    f.site.accept(&f.module);
    f.reject(
        19,
        I::Ret {
            value: f.site.result,
        },
    );
    for handler in [0, 1, 2, 3] {
        f.reject(
            -2,
            I::TryBegin {
                handler_offset: handler + 2,
            },
        );
    }
}

#[test]
fn noncanonical_wire_after_the_two_consumers_is_not_a_proof() {
    let mut f = Loop::new();
    let id = f.site.caller;
    let ret = f.code.last().unwrap();
    let ret_bytes = encode_instruction(ret, &mut Default::default());
    let last_zero = f.module.bytecode.len() - ret_bytes - 1;
    assert_eq!(f.module.bytecode[last_zero], 0);
    // Re-express the final LoadI zero in two bytes. All control targets and
    // decoded operations remain unchanged, so comparing the IR is insufficient.
    f.module.bytecode.insert(last_zero, 0x80);
    f.module.get_function_mut(id).unwrap().bytecode_length += 1;
    assert_eq!(body(&f.module, id), f.code);
    assert!(f.site.check(&f.module).is_none());
}

#[test]
fn malformed_binding_projection_tag_and_registers_do_not_authorize_reuse() {
    let mut f = Loop::new();
    let a = f.site.call;
    let I::IsVar { dst, value, tag } = f.code[a + 1] else {
        unreachable!()
    };
    f.reject(-1, I::Nop);
    f.reject(
        1,
        I::IsVar {
            dst,
            value,
            tag: tag ^ 1,
        },
    );
    f.reject(
        1,
        I::IsVar {
            dst: value,
            value,
            tag,
        },
    );
    f.reject(
        2,
        I::JmpIf {
            cond: f.flag,
            offset: 8,
        },
    );
    f.reject(
        2,
        I::JmpIf {
            cond: dst,
            offset: 1,
        },
    );
    let variant = f.site.result;
    f.reject(
        3,
        I::GetVariantData {
            dst: f.scratch,
            variant,
            field: 1,
        },
    );
    f.reject(
        3,
        I::GetVariantData {
            dst: variant,
            variant,
            field: 0,
        },
    );
    let outside = Reg(f.module.get_function(f.site.caller).unwrap().register_count);
    f.reject(
        3,
        I::GetVariantData {
            dst: outside,
            variant,
            field: 0,
        },
    );
}

#[test]
fn refusal_identifies_the_observer_in_linked_and_wire_only_bodies() {
    let mut f = Loop::new();
    let s = f.site;
    let at = s.call + 11;
    for op in [
        I::Ret { value: s.result },
        I::Ref {
            dst: f.scratch,
            src: s.result,
        },
        I::Jmp { offset: -11 },
    ] {
        f.code[at] = op.clone();
        replace(&mut f.module, s.caller, &f.code);
        // Mutation fixtures append a replacement body and deliberately leave
        // the old function bytes unreferenced. Remove cached ordinals in
        // place. The unmodified image roundtrip is tested separately.
        let mut wire = f.module.clone();
        for id in [s.caller, s.producer] {
            wire.get_function_mut(id).unwrap().instructions = None;
        }
        for m in [&f.module, &wire] {
            let refusal = private_scalar_step(m, s.caller, s.call, s.producer).unwrap_err();
            let pos = match (&op, refusal) {
                (I::Ret { .. }, StepRefusal::ReadAfterTransfer(p))
                | (I::Ref { .. }, StepRefusal::SlotAlias(p))
                | (I::Jmp { .. }, StepRefusal::ExtraEntry(p)) => p,
                _ => panic!("wrong refusal for {op:?}: {refusal:?}"),
            };
            assert_eq!(pos.ordinal, at);
            let body = m.get_function(s.caller).unwrap();
            let data =
                &m.bytecode[body.bytecode_offset as usize..][..body.bytecode_length as usize];
            let mut pc = 0;
            for _ in 0..at {
                crate::bytecode::decode_instruction(data, &mut pc).unwrap();
            }
            assert_eq!(pos.byte_offset, pc);
        }
    }
    assert_eq!(
        private_scalar_step(&f.module, s.caller, usize::MAX, s.producer),
        Err(StepRefusal::ExpectedMethod)
    );
}

#[test]
fn early_step_clear_cannot_move_cleanup_or_cancel_an_implicit_loan() {
    let mut f = Loop::new();
    let site = f.site;
    let call = site.call;
    let clear = I::LoadUnit { dst: site.result };
    // The empty edge still enters cursor cleanup first. Both normal
    // continuations overwrite the dead shell before any further use.
    f.code[call + 4] = clear.clone();
    f.code[call + 11] = clear.clone();
    replace(&mut f.module, site.caller, &f.code);
    site.accept(&f.module);

    f.reject(10, clear);
    f.reject(
        4,
        I::Mov {
            dst: f.scratch,
            src: site.result,
        },
    );
    f.reject(
        11,
        I::Mov {
            dst: f.scratch,
            src: site.result,
        },
    );

    // A previous method call can lend the slot without an explicit Ref.
    // A Unit write after the new projection never discharges that grant.
    let mut previous = f.code[call].clone();
    let I::CallM { dst, receiver, .. } = &mut previous else {
        unreachable!()
    };
    *dst = f.scratch;
    *receiver = site.result;
    f.code[call - 2] = previous;
    replace(&mut f.module, site.caller, &f.code);
    assert!(matches!(
        private_scalar_step(&f.module, site.caller, call, site.producer),
        Err(StepRefusal::SlotAlias(at)) if at.ordinal == call - 2
    ));
}
