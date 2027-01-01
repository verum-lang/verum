//! Facts about successful operations on one native control-flow path.
use super::*;
use ArrayElemKind::{Float, Int, TaggedValue};
use CseBinOp::{Add, Mul, Sub};
use CseOperand::{Const, Vn};

#[test]
fn stores_forget_possible_aliases_but_keep_bounds_and_scalar_values() {
    let mut b = BlockFacts::<u8>::default();
    b.insert_bin_cse(Sub, Vn(3), Const(-1), 7, 2);
    b.record_bound_checked(0, None, Vn(3));
    b.insert_gete_cse(0, Vn(3), Float, 8, 4);
    b.insert_gete_cse(1, Vn(3), Float, 9, 5);
    b.insert_getf_cse(2, 0, ScalarSlotKind::Int, 10, 6);
    b.after_sete(0, Vn(3), Float, Some((11, 7)));
    assert_eq!(b.find_gete_cse(0, Vn(3), Float), Some((11, 7)));
    assert_eq!(b.find_gete_cse(0, Const(3), Float), None);
    assert_eq!(b.find_gete_cse(0, Vn(3), Int), None);
    assert_eq!(b.find_gete_cse(1, Vn(3), Float), None);
    assert_eq!(b.find_getf_cse(2, 0, ScalarSlotKind::Int), None);
    assert!(!b.is_fp_in_cse(4) && !b.is_fp_in_cse(5) && !b.is_gpr_in_cse(6));
    b.insert_getf_cse(2, 0, ScalarSlotKind::Int, 12, 6);
    b.clear_view_reads();
    assert_eq!(b.find_getf_cse(2, 0, ScalarSlotKind::Int), None);
    assert_eq!(b.find_gete_cse(0, Vn(3), Float), None);
    assert_eq!(b.find_bin_cse(Sub, Vn(3), Const(-1)), Some((7, 2)));
    assert!(b.is_bound_checked(0, None, Vn(3)));
}

#[test]
fn scratch_only_and_tagged_stores_offer_no_forwarding() {
    let mut b = BlockFacts::<u8>::default();
    for (elem, src) in [(Int, None), (Float, None), (TaggedValue, Some((8, 4)))] {
        b.insert_gete_cse(0, Vn(1), elem, 7, 2);
        b.insert_getf_cse(1, 0, ScalarSlotKind::Bool, 9, 6);
        b.after_sete(0, Vn(1), elem, src);
        assert_eq!(b.find_gete_cse(0, Vn(1), elem), None);
        assert_eq!(b.find_getf_cse(1, 0, ScalarSlotKind::Bool), None);
        assert!(!b.is_gpr_in_cse(4) && !b.is_fp_in_cse(4));
    }
}

#[test]
fn equal_register_numbers_in_different_banks_are_independent() {
    let mut b = BlockFacts::<u8>::default();
    b.after_sete(0, Vn(3), Int, Some((4, 5)));
    b.insert_gete_cse(1, Vn(3), TaggedValue, 4, 5);
    b.insert_getf_cse(2, 0, ScalarSlotKind::Bool, 4, 5);
    b.insert_bin_cse(Mul, Vn(1), Vn(2), 4, 5);
    b.insert_gete_cse(3, Vn(3), Float, 6, 5);
    b.insert_getf_cse(4, 1, ScalarSlotKind::Float, 6, 5);
    assert!(b.is_gpr_in_cse(5) && b.is_fp_in_cse(5));
    b.invalidate_cse_gpr(5);
    assert!(!b.is_gpr_in_cse(5) && b.is_fp_in_cse(5));
    assert_eq!(b.find_gete_cse(0, Vn(3), Int), None);
    assert_eq!(b.find_gete_cse(1, Vn(3), TaggedValue), None);
    assert_eq!(b.find_getf_cse(2, 0, ScalarSlotKind::Bool), None);
    assert_eq!(b.find_bin_cse(Mul, Vn(1), Vn(2)), None);
    assert_eq!(b.find_gete_cse(3, Vn(3), Float), Some((6, 5)));
    assert_eq!(b.find_getf_cse(4, 1, ScalarSlotKind::Float), Some((6, 5)));
    b.insert_getf_cse(2, 0, ScalarSlotKind::Int, 7, 5);
    b.invalidate_cse_fp(5);
    assert!(b.is_gpr_in_cse(5) && !b.is_fp_in_cse(5));
    assert_eq!(b.find_gete_cse(3, Vn(3), Float), None);
    assert_eq!(b.find_getf_cse(4, 1, ScalarSlotKind::Float), None);
    assert_eq!(b.find_getf_cse(2, 0, ScalarSlotKind::Int), Some((7, 5)));
}

#[test]
fn dynamic_bounds_are_view_local_and_fixed_bounds_require_equal_lengths() {
    let mut b = BlockFacts::<u8>::default();
    b.record_bound_checked(0, None, Vn(9));
    assert!(b.is_bound_checked(0, None, Vn(9)));
    assert!(!b.is_bound_checked(1, None, Vn(9)));
    assert!(!b.is_bound_checked(1, Some(4), Vn(9)));
    b.record_bound_checked(2, Some(4), Vn(9));
    assert!(b.is_bound_checked(3, Some(4), Vn(9)));
    assert!(!b.is_bound_checked(3, Some(3), Vn(9)));
    assert!(!b.is_bound_checked(3, None, Vn(9)));
    assert!(!b.is_bound_checked(2, Some(4), Const(9)));
    assert!(!b.is_bound_checked(2, Some(4), Vn(10)));
}

#[test]
fn block_entry_forgets_all_tables_even_when_value_numbers_repeat() {
    let mut b = BlockFacts::<u8>::default();
    let old = b.vn_of(2);
    assert_eq!(old, 1);
    for op in [Add, Mul, Sub] {
        b.insert_bin_cse(op, Const(-7), Vn(old), 8, 3);
        assert_eq!(b.find_bin_cse(op, Const(-7), Vn(old)), Some((8, 3)));
        assert_eq!(
            b.find_bin_cse(op, Vn(old), Const(-7)),
            (op != Sub).then_some((8, 3))
        );
    }
    b.after_sete(0, Vn(old), Int, Some((9, 4)));
    assert_eq!(b.find_gete_cse(0, Vn(old), Int), Some((9, 4)));
    b.insert_getf_cse(1, 0, ScalarSlotKind::Float, 10, 5);
    b.record_bound_checked(0, None, Vn(old));
    b.clear();
    let new = b.vn_of(3);
    assert_eq!(new, old);
    assert_ne!(b.vn_of(2), new);
    assert!(!b.is_bound_checked(0, None, Vn(new)));
    assert_eq!(b.find_gete_cse(0, Vn(new), Int), None);
    assert_eq!(b.find_getf_cse(1, 0, ScalarSlotKind::Float), None);
    for op in [Add, Mul, Sub] {
        assert_eq!(b.find_bin_cse(op, Const(-7), Vn(new)), None);
    }
}

#[test]
fn value_numbers_survive_only_while_the_slot_is_tracked_and_unchanged() {
    let mut b = BlockFacts::<u8>::default();
    let n = b.fresh_vn();
    assert_ne!(n, 0);
    b.set_reg_vn(255, n);
    assert_eq!(b.vn_of(255), n);
    b.set_reg_vn(255, 0);
    let other = b.vn_of(255);
    assert_ne!(other, n);
    assert_eq!(b.vn_of(255), other);
    for r in [256, u16::MAX] {
        b.set_reg_vn(r, n);
        let first = b.vn_of(r);
        assert_ne!(first, n);
        assert_ne!(b.vn_of(r), first);
    }
    assert_eq!(b.vn_of(255), other);
}
