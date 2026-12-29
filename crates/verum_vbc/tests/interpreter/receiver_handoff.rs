use super::*;
use crate::{bytecode::encode_instruction, instruction::RegRange};
use verum_common::List;

fn wrapper(before: &[I], after: &[I]) -> (List<u8>, u32) {
    let mut body = Default::default();
    for i in before {
        encode_instruction(i, &mut body);
    }
    encode_instruction(
        &I::CallM {
            receiver: Reg(0),
            dst: Reg(1),
            args: RegRange::new(Reg(0), 0),
            method_id: 17,
        },
        &mut body,
    );
    let resume = body.len() as u32;
    for i in after {
        encode_instruction(i, &mut body);
    }
    (List::from(body), resume)
}

#[test]
fn value_handoff_requires_the_selected_site_and_independent_result() {
    let tail = [
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::Ret { value: Reg(2) },
    ];
    let (mut body, pc) = wrapper(&[], &tail);
    let test = |b: &[u8]| forwards(b, 3, pc, Reg(0), Reg(1));
    assert!(test(&body));
    assert!(!forwards(&body, 2, pc, Reg(0), Reg(1)));
    assert!(!forwards(&body, 3, pc + 1, Reg(0), Reg(1)));
    assert!(!forwards(&body, 3, pc, Reg(1), Reg(1)));
    assert!(!forwards(&body, 3, pc, Reg(0), Reg(2)));
    assert!(!test(&wrapper(&[], &[I::Ret { value: Reg(0) }]).0));
    for n in 0..body.len() {
        assert!(!test(&body.as_slice()[..n]));
    }
    body.push(crate::instruction::Opcode::Nop as u8);
    assert!(!test(&body));
    let (body, pc) = wrapper(
        &[I::Ref {
            dst: Reg(2),
            src: Reg(0),
        }],
        &tail,
    );
    assert!(!forwards(&body, 3, pc, Reg(0), Reg(1)));
}

#[test]
fn a_second_grant_never_inherits_an_earlier_handoff() {
    let mut h = History::default();
    h.grant(Reg(2), Some(FunctionId(7)), 8);
    assert_eq!(h.first, Some((Reg(2), 8, FunctionId(7))));
    h.resume(0b100);
    assert!(h.first.is_none());
    h.grant(Reg(26), None, 18);
    assert_eq!(h.by_value, 0b100);
    h.grant(Reg(2), None, 28);
    assert_eq!(h.by_value, 0);
    assert!(h.first.is_none());
    h.grant(Reg(64), Some(FunctionId(7)), 32);
    assert!(h.first.is_none());
}

#[test]
fn a_tail_transfer_cannot_authenticate_a_replacement_frame() {
    let tail = [I::Ret { value: Reg(1) }];
    let (body, pc) = wrapper(
        &[I::TailCall {
            func_id: 7,
            args: RegRange::new(Reg(0), 1),
        }],
        &tail,
    );
    assert!(!forwards(&body, 2, pc, Reg(0), Reg(1)));
    let mut h = History::default();
    h.grant(Reg(0), Some(FunctionId(7)), 12);
    h.next_call();
    assert!(h.first.is_none());
}
