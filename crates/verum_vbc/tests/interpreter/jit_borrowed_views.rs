//! Compare the compact group table with independently resolved per-reader
//! views, including reversed projections and a change of live receiver.
use super::{MAX_READERS, Reader, ViewPlan};
use crate::{
    Value,
    instruction::Reg,
    interpreter::{Interpreter, dispatch_table::handlers},
    jit::{
        JitArrayView,
        verify::{ArrayElemKind, VerifiedArrayViewParam as Param, ViewKind},
    },
    module::{FunctionId, VbcModule},
    types::TypeId,
};
use verum_common::List;

const ROW: TypeId = TypeId(TypeId::FIRST_USER);
const ROOT: Param = Param {
    param_idx: 0,
    view_idx: 0,
    writable: false,
    kind: ViewKind::Record {
        type_id: ROW,
        field_count: 3,
    },
};

fn field(view_idx: u8, field_idx: u16, fixed_len: Option<u64>) -> Param {
    Param {
        view_idx,
        kind: ViewKind::RecordFieldArray {
            owner_view_idx: 0,
            field_idx,
            fixed_len,
            elem: ArrayElemKind::Int,
        },
        ..ROOT
    }
}

fn readers(n: usize) -> List<Reader> {
    List::from_iter((0..n).map(|i| Reader {
        entry_ptr: i + 1,
        view_start: u16::MAX,
    }))
}

#[test]
fn one_window_covers_all_prefixes_in_either_order() {
    let full = [ROOT, field(1, 0, None), field(2, 1, None)];
    for longest in [0, MAX_READERS - 1] {
        let mut layouts = [&full[..1]; MAX_READERS];
        layouts[1] = &full[..2];
        layouts[longest] = &full;
        let mut calls = readers(MAX_READERS);
        let plan = ViewPlan::pack(&layouts, calls.as_mut_slice()).unwrap();
        assert_eq!(plan.slots, full.len());
        assert_eq!(plan.windows.len(), 1);
        assert_eq!(plan.windows[0].checks.as_slice(), &full);
        assert!(plan.copies.is_empty());
        assert!(
            calls
                .iter()
                .enumerate()
                .all(|(i, call)| call.entry_ptr == i + 1 && call.view_start == 0)
        );
    }
}

fn row(vm: &mut Interpreter, n: usize) -> Value {
    let values = [3, 5, 7, 11].map(Value::from_i64);
    let fields = [n, 1, 3].map(|len| vm.alloc_list(&values[..len]).unwrap());
    row_with_fields(vm, fields)
}

fn row_with_fields(vm: &mut Interpreter, fields: [Value; 3]) -> Value {
    let object = vm
        .state
        .heap
        .alloc_with_init(ROW, size_of_val(&fields), |bytes| {
            for (slot, field) in bytes.chunks_exact_mut(size_of::<Value>()).zip(fields) {
                slot.copy_from_slice(&field.to_bits().to_ne_bytes());
            }
        })
        .unwrap();
    Value::from_ptr(object.as_ptr())
}

#[test]
fn reader_transfer_requires_both_the_same_slot_loan_and_the_same_owner() {
    let mut vm = Interpreter::new(VbcModule::new("reader_binding".into()).into());
    vm.state
        .call_stack
        .push_frame(FunctionId(0), 2, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(2);
    let a = row(&mut vm, 2);
    let b = row(&mut vm, 2);
    let loan = |vm: &Interpreter, reg| handlers::borrowed_receiver(&vm.state, Reg(reg)).unwrap();

    vm.state.set_reg(Reg(0), a);
    let first = loan(&vm, 0);
    assert!(first.same_binding(&loan(&vm, 0)));
    // Ordinary moves preserve a slot's generation. Equal CBGR references
    // therefore cannot distinguish different records of the same shape.
    vm.state.set_reg(Reg(0), b);
    let moved = loan(&vm, 0);
    assert_eq!(first.reference.bits(), moved.reference.bits());
    assert!(!first.same_binding(&moved));

    vm.state.set_reg(Reg(1), b);
    assert!(!moved.same_binding(&loan(&vm, 1)));
    vm.state.registers.bump_generation(0);
    let fresh = loan(&vm, 0);
    assert_ne!(fresh.reference.bits(), moved.reference.bits());
    assert!(!moved.same_binding(&fresh));
    assert!(fresh.same_binding(&loan(&vm, 0)));
    vm.state.cbgr_deref_source = Some((0, b.as_ptr::<u8>().addr()));
    assert!(handlers::borrowed_receiver(&vm.state, Reg(0)).is_none());
}

#[test]
fn a_live_field_loan_can_change_between_readers_of_the_same_record() {
    let mut vm = Interpreter::new(VbcModule::new("borrowed_field".into()).into());
    vm.state
        .call_stack
        .push_frame(FunctionId(0), 2, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(2);
    let first = vm.alloc_list(&[3, 5].map(Value::from_i64)).unwrap();
    let second = vm.alloc_list(&[7, 11].map(Value::from_i64)).unwrap();
    vm.state.set_reg(Reg(1), first);
    let slot = handlers::borrowed_receiver(&vm.state, Reg(1))
        .unwrap()
        .reference;
    let indirect = row_with_fields(&mut vm, [slot, first, second]);
    let direct = row_with_fields(&mut vm, [first, first, second]);
    let mut calls = readers(2);
    for length in [None, Some(2)] {
        let layout = [ROOT, field(1, 0, length)];
        let plan = ViewPlan::pack(&[&layout, &layout], calls.as_mut_slice()).unwrap();
        let mut views = [JitArrayView::default(); 2];
        vm.state.set_reg(Reg(0), indirect);
        let reference = handlers::borrowed_receiver(&vm.state, Reg(0))
            .unwrap()
            .reference;
        // A normal call can resolve the current list at each entry. A
        // group would retain the first pointer across the write to r1.
        let actual = [first, second].map(|list| {
            vm.state.set_reg(Reg(1), list);
            assert!(handlers::jit_views::resolve_live_view_table_with_receiver(
                &vm.state,
                vm.state.reg_base(),
                Some(reference),
                0,
                &layout,
                &mut views,
            ));
            let data = views[1].data;
            assert!(!plan.resolve(&vm.state, reference, &mut views));
            data
        });
        assert_ne!(actual[0], actual[1]);
        vm.state.set_reg(Reg(0), direct);
        let reference = handlers::borrowed_receiver(&vm.state, Reg(0))
            .unwrap()
            .reference;
        assert!(plan.resolve(&vm.state, reference, &mut views));
        assert_eq!(views[1].data, actual[0]);
    }
}

#[test]
fn a_second_register_hop_does_not_prove_a_stable_group_receiver() {
    let mut vm = Interpreter::new(VbcModule::new("borrowed_root".into()).into());
    vm.state
        .call_stack
        .push_frame(FunctionId(0), 2, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(2);
    let owner = row(&mut vm, 2);
    vm.state.set_reg(Reg(1), owner);
    let inner = handlers::borrowed_receiver(&vm.state, Reg(1))
        .unwrap()
        .reference;
    vm.state.set_reg(Reg(0), inner);
    let outer = Value::cbgr_regref(0, vm.state.registers.get_generation(0), false);
    let mut views = [JitArrayView::default()];
    assert!(handlers::jit_views::resolve_live_view_table_with_receiver(
        &vm.state,
        0,
        Some(outer),
        0,
        &[ROOT],
        &mut views,
    ));
    assert!(!handlers::jit_views::resolve_reader_views(
        &vm.state,
        0,
        Some(outer),
        0,
        &[ROOT],
        &mut views,
    ));
}

#[test]
fn longer_second_reader_can_shift_the_first_without_reordering_calls() {
    let mut vm = Interpreter::new(VbcModule::new("reader_order".into()).into());
    vm.state
        .call_stack
        .push_frame(FunctionId(0), 1, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(1);
    let owner = row(&mut vm, 2); // lengths 2, 1 and 3 distinguish the fields
    vm.state.set_reg(Reg(0), owner);
    let reference = handlers::borrowed_receiver(&vm.state, Reg(0))
        .unwrap()
        .reference;
    let all = [
        ROOT,
        field(1, 0, None),
        field(2, 1, None),
        field(3, 2, None),
    ];
    let mut separate = [JitArrayView::default(); 4];
    assert!(handlers::jit_views::resolve_live_view_table_with_receiver(
        &vm.state,
        vm.state.reg_base(),
        Some(reference),
        0,
        &all,
        &mut separate,
    ));

    // The second reader uses fields 0 and 1. Only field 0 permits the
    // shorter reader to share its prefix. Field 1 is copied, field 2 checked.
    for (idx, start) in [(0, 0), (1, 3), (2, 3)] {
        let first = [ROOT, field(1, idx, None)];
        let mut calls = readers(2);
        let plan = ViewPlan::pack(&[&first, &all[..3]], calls.as_mut_slice()).unwrap();
        assert_eq!((calls[0].entry_ptr, calls[1].entry_ptr), (1, 2));
        assert_eq!((calls[0].view_start, calls[1].view_start), (start, 0));
        assert_eq!(plan.slots, if start == 0 { 3 } else { 5 });
        if idx == 1 {
            assert_eq!(plan.copies.as_slice(), &[(2, 4)]);
        } else {
            assert!(plan.copies.is_empty());
        }

        let mut packed = [JitArrayView::default(); 5];
        assert!(plan.resolve(&vm.state, reference, &mut packed[..plan.slots]));
        let base = usize::from(calls[0].view_start);
        for (slot, source) in [
            (base, 0),
            (base + 1, usize::from(idx) + 1),
            (0, 0),
            (1, 1),
            (2, 2),
        ] {
            let (actual, expected) = (packed[slot], separate[source]);
            assert_eq!((actual.data, actual.len), (expected.data, expected.len));
        }
    }
}

#[test]
fn mixed_windows_validate_each_projection_once_per_live_receiver() {
    let ab = [ROOT, field(1, 0, None), field(2, 1, None)];
    let ba = [ROOT, field(1, 1, None), field(2, 0, None)];
    let bc = [ROOT, field(1, 1, None), field(2, 2, None)];
    let layouts = [&ab[..], &ba, &bc, &ba[..2], &bc];
    let mut calls = readers(layouts.len());
    let plan = ViewPlan::pack(&layouts, calls.as_mut_slice()).unwrap();
    assert_eq!(plan.slots, 9);
    assert_eq!(
        plan.windows.iter().map(|w| w.checks.len()).sum::<usize>(),
        4
    );
    assert_eq!(plan.copies.len(), 3);
    assert_eq!(calls[1].view_start, calls[3].view_start);
    assert_eq!(calls[2].view_start, calls[4].view_start);

    let mut vm = Interpreter::new(VbcModule::new("borrowed_views".into()).into());
    vm.state
        .call_stack
        .push_frame(FunctionId(0), 1, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(1);
    let mut views = [JitArrayView::default(); 9];
    for n in [2, 4] {
        let owner = row(&mut vm, n);
        vm.state.set_reg(Reg(0), owner);
        let reference = handlers::borrowed_receiver(&vm.state, Reg(0))
            .unwrap()
            .reference;
        assert!(plan.resolve(&vm.state, reference, &mut views));
        assert_eq!(views[1].len, n as u64);
        for (call, layout) in calls.iter().zip(layouts) {
            let mut separate = [JitArrayView::default(); 3];
            assert!(handlers::jit_views::resolve_live_view_table_with_receiver(
                &vm.state,
                vm.state.reg_base(),
                Some(reference),
                0,
                layout,
                &mut separate,
            ));
            let start = usize::from(call.view_start);
            for (actual, expected) in views[start..start + layout.len()].iter().zip(separate) {
                assert_eq!((actual.data, actual.len), (expected.data, expected.len));
            }
        }
    }

    // The same physical field under a stronger bound needs a fresh check.
    let bounded = [ROOT, field(1, 0, Some(2))];
    let plan = ViewPlan::pack(&[&ab, &bounded], &mut calls.as_mut_slice()[..2]).unwrap();
    assert_eq!(plan.slots, 5);
    assert!(plan.copies.is_empty());
    let reference = handlers::borrowed_receiver(&vm.state, Reg(0))
        .unwrap()
        .reference;
    assert!(!plan.resolve(&vm.state, reference, &mut views[..5]));
}

#[test]
fn invalid_projection_cannot_reuse_a_valid_slot() {
    let valid = field(1, 0, None);
    for bad in [
        Param {
            writable: true,
            ..valid
        },
        Param {
            param_idx: 1,
            ..valid
        },
        Param {
            view_idx: 0,
            ..valid
        },
        field(1, 3, None),
        Param {
            kind: ViewKind::RecordFieldArray {
                owner_view_idx: 1,
                field_idx: 0,
                fixed_len: None,
                elem: ArrayElemKind::Int,
            },
            ..valid
        },
    ] {
        let mut calls = readers(2);
        assert!(ViewPlan::pack(&[&[ROOT, valid], &[ROOT, bad]], calls.as_mut_slice()).is_none());
    }
}

#[test]
fn reader_edge_resolves_only_the_missing_suffix_at_the_second_ref() {
    let pack = |layout: &[Param]| ViewPlan::pack(&[layout], readers(1).as_mut_slice()).unwrap();
    let one = [ROOT, field(1, 0, None)];
    let two = [ROOT, one[1], field(2, 1, None)];
    let a = pack(&one);
    let b = pack(&two);
    assert!(a.checked_suffix(&a).unwrap().is_empty());
    assert!(a.checked_suffix(&b).unwrap().is_empty());
    let tail = b.checked_suffix(&a).unwrap();
    assert_eq!(tail, &two[2..]);
    assert!(
        pack(&[ROOT, field(1, 1, None)])
            .checked_suffix(&a)
            .is_none()
    );
    assert!(
        pack(&[ROOT, field(1, 0, Some(3))])
            .checked_suffix(&a)
            .is_none()
    );

    let mut vm = Interpreter::new(VbcModule::new("extended_views".into()).into());
    vm.state
        .call_stack
        .push_frame(FunctionId(0), 2, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(2);
    let first = vm.alloc_list(&[Value::from_i64(3)]).unwrap();
    let second = vm.alloc_list(&[5, 7].map(Value::from_i64)).unwrap();
    vm.state.set_reg(Reg(1), second);
    let indirect = handlers::borrowed_receiver(&vm.state, Reg(1))
        .unwrap()
        .reference;
    for field in [second, indirect] {
        let owner = row_with_fields(&mut vm, [first, field, first]);
        vm.state.set_reg(Reg(0), owner);
        let loan = handlers::borrowed_receiver(&vm.state, Reg(0))
            .unwrap()
            .reference;
        let mut views = [JitArrayView::default(); 3];
        assert!(a.resolve(&vm.state, loan, &mut views[..2]));
        assert!(views[2].data.is_null());
        let prefix = views.map(|v| (v.data, v.len));
        let extended = handlers::jit_views::resolve_reader_views(
            &vm.state,
            0,
            Some(loan),
            0,
            tail,
            &mut views,
        );
        let mut full = [JitArrayView::default(); 3];
        assert_eq!(extended, b.resolve(&vm.state, loan, &mut full));
        assert_eq!(extended, field.bits() == second.bits());
        assert_eq!(views.map(|v| (v.data, v.len))[..2], prefix[..2]);
        if extended {
            assert_eq!(
                views.map(|v| (v.data, v.len)),
                full.map(|v| (v.data, v.len))
            );
        }
    }
}

#[test]
fn reader_edge_fresh_field_requires_its_own_exact_extent() {
    let prefix = [ROOT, field(1, 0, None)];
    let extended = [ROOT, prefix[1], field(2, 1, Some(2))];
    let plan = ViewPlan::pack(&[&prefix], readers(1).as_mut_slice()).unwrap();
    let next = ViewPlan::pack(&[&extended], readers(1).as_mut_slice()).unwrap();
    let suffix = next.checked_suffix(&plan).unwrap();
    let mut vm = Interpreter::new(VbcModule::new("checked_suffix".into()).into());
    vm.state
        .call_stack
        .push_frame(FunctionId(0), 1, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(1);
    let fixed = vm.alloc_list(&[8, 9].map(Value::from_i64)).unwrap();
    for len in [2, 1, 3, 0, 2] {
        let input = [1, 2, 3].map(Value::from_i64);
        let later = vm.alloc_list(&input[..len]).unwrap();
        let owner = row_with_fields(&mut vm, [fixed, later, fixed]);
        vm.state.set_reg(Reg(0), owner);
        let loan = handlers::borrowed_receiver(&vm.state, Reg(0))
            .unwrap()
            .reference;
        let mut views = [JitArrayView::default(); 3];
        assert!(plan.resolve(&vm.state, loan, &mut views[..2]));
        assert!(views[2].data.is_null());
        let valid = handlers::jit_views::resolve_reader_views(
            &vm.state,
            0,
            Some(loan),
            0,
            suffix,
            &mut views,
        );
        assert_eq!(valid, len == 2);
        assert_eq!(
            valid,
            next.resolve(&vm.state, loan, &mut [JitArrayView::default(); 3])
        );
        assert_eq!(views[2].data.is_null(), !valid);
    }
}

#[test]
fn reader_window_excludes_unreachable_slots_and_preserves_group_outputs() {
    use super::{ReaderWindow, STACK_REG_WINDOW};

    assert!(ReaderWindow::new(0).is_none());
    assert!(ReaderWindow::new((STACK_REG_WINDOW + 1) as u16).is_none());
    for registers in [1, 13, STACK_REG_WINDOW] {
        let w = ReaderWindow::new(registers as u16).unwrap();
        assert_eq!(w.slots(1), registers);
        for readers in 2..=MAX_READERS {
            assert_eq!(w.slots(readers), registers + readers);
        }
    }
}

impl super::Group {
    pub(in crate::jit) fn test_frame_bounds(&self) -> (usize, usize, usize) {
        (self.window.registers(), self.room, self.frames)
    }
}
