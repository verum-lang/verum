use super::{Reg, RegRange, RegisterFile, TaskRegisters, Value};
use crate::module::CType;

fn untraced() -> bool {
    !super::env_flags::is_set(super::Flag::TrapSelfref)
}

#[test]
fn direct_and_paged_slots_preserve_the_same_words_across_growth() {
    let mut flat = RegisterFile::with_capacity(2);
    let mut paged = RegisterFile::with_capacity(2);
    let mut other = TaskRegisters::default();
    for file in [&mut flat, &mut paged] {
        file.push_frame(2);
        file.set(0, Reg(2), Value::from_bool(false));
        assert!(file.get(0, Reg(2)).is_unit());
        assert!(!file.direct_access());
        file.set(0, Reg(0), Value::from_i64(73));
        assert_eq!(file.direct_access(), untraced());
        file.set(0, Reg(2), Value::from_bool(true));
        assert!(file.get(0, Reg(2)).is_unit());
    }
    paged.switch_task(&mut other);
    assert!(!paged.direct_access());
    // The other task has no live slots yet. It must not touch the parked root.
    paged.set(0, Reg(0), Value::from_i64(17));
    assert!(paged.get(0, Reg(0)).is_unit());
    paged.push_frame(2);
    assert_ne!(paged.physical_slot(0), 0);
    assert_eq!(flat.push_frame(256), 2);
    assert_eq!(paged.push_frame(256), 2);
    let words = [
        (0, Value::from_i64(-11)),
        (1, Value::from_bool(true)),
        (61, Value::from_f64(-0.0)),
        (62, Value::cbgr_regref(0, 2, true)),
        (127, Value::cbgr_regref(0, 2, false)),
        (128, Value::nil()),
        (255, Value::from_i64(513)),
    ];
    for (reg, word) in words {
        flat.set(2, Reg(reg), word);
        paged.set(2, Reg(reg), word);
    }
    assert_eq!(flat.direct_access(), untraced());
    assert!(!paged.direct_access());
    for (reg, word) in words {
        assert_eq!(flat.get(2, Reg(reg)).to_bits(), word.to_bits());
        assert_eq!(paged.get(2, Reg(reg)).to_bits(), word.to_bits());
    }
    paged.pop_frame(0);
    paged.switch_task(&mut other);
    assert_eq!(paged.get(0, Reg(0)).as_i64(), 73);
    assert!(!paged.try_push_plain_call(0, 2, 1, RegRange::new(Reg(0), 1)));
    paged.clear();
    assert!(!paged.direct_access());
    paged.push_frame(1);
    assert!(paged.get(0, Reg(0)).is_unit());
    paged.set(0, Reg(0), Value::from_bool(true));
    assert_eq!(paged.direct_access(), untraced());
}

#[test]
fn a_plain_call_observes_the_write_trap_even_before_the_first_relative_store() {
    let mut file = RegisterFile::with_capacity(4);
    file.push_frame(2);
    file.set_absolute(0, Value::from_i64(73));
    assert!(!file.direct_access());
    let arg = RegRange::new(Reg(0), 1);
    assert!(!file.try_push_plain_call(0, 2, 3, arg));
    assert!(!file.direct_access());
    assert_eq!(file.try_push_plain_call(0, 2, 2, arg), untraced());
    assert_eq!(file.direct_access(), untraced());
    if untraced() {
        assert_eq!(file.get(2, Reg(0)).as_i64(), 73);
        assert!(file.get(2, Reg(1)).is_unit());
        file.pop_frame(2);
    }
    assert_eq!(file.top(), 2);
    file.clear();
    assert!(!file.direct_access());
}

#[test]
fn native_slots_revoke_direct_access_until_the_last_cell_retires() {
    let mut file = RegisterFile::with_capacity(8);
    file.push_frame(2);
    file.set(0, Reg(0), Value::from_i64(257));
    file.set(0, Reg(1), Value::from_i64(258));
    assert!(file.expose_scalar(0, CType::Bool, 1).is_none());
    assert_eq!(file.direct_access(), untraced());
    let (generation, epoch) = file.get_generation_epoch(1);
    let first = file.expose_scalar(0, CType::U8, 1).unwrap();
    assert!(!file.direct_access());
    let second = file.expose_scalar(1, CType::U8, 1).unwrap();
    assert_eq!(file.get(0, Reg(0)).as_i64(), 1);
    file.set(0, Reg(0), Value::unit());
    assert!(file.is_retired_scalar_address(first as usize));
    assert!(!file.direct_access());
    assert!(!file.try_push_plain_call(0, 2, 2, RegRange::new(Reg(0), 2)));
    assert_eq!(file.top(), 2);
    file.set(0, Reg(1), Value::from_i64(513));
    assert_eq!(file.get(0, Reg(1)).as_i64(), 1);
    assert!(file.validate_ref(1, generation, epoch));
    file.bump_generation(1);
    assert!(file.is_retired_scalar_address(second as usize));
    assert!(!file.validate_ref(1, generation, epoch));
    file.set(0, Reg(0), Value::from_i64(123));
    assert_eq!(file.direct_access(), untraced());
    assert_eq!(file.get(0, Reg(1)).as_i64(), 1);
    file.clear();
    file.push_frame(2);
    assert!(file.get(0, Reg(1)).is_unit());
    assert!(!file.validate_ref(1, generation, epoch));
}

#[test]
fn exposed_and_ordinary_slots_coexist_until_the_last_cell_is_retired() {
    let mut file = RegisterFile::new();
    let caller = file.push_frame(3);
    let base = file.push_frame(2);
    let slot = file.physical_slot(base);
    file.set(base, Reg(0), Value::from_i64(258));
    assert_eq!(file.get_absolute(slot).as_i64(), 258);

    let address = file.expose_scalar(slot, CType::U8, 1).unwrap();
    assert_eq!(file.get(base, Reg(0)).as_i64(), 2);
    assert!(file.live_slot_mut(slot).is_none());

    // The same logical register in the caller has no native storage.
    file.set(caller, Reg(0), Value::from_i64(259));
    assert_eq!(file.get(caller, Reg(0)).as_i64(), 259);
    file.set_absolute(slot + 1, Value::from_i64(260));
    assert_eq!(file.get(base, Reg(1)).as_i64(), 260);

    file.set(base, Reg(0), Value::from_i64(511));
    assert_eq!(file.get_absolute(slot).as_i64(), 255);
    file.set_absolute(slot, Value::from_i64(257));
    assert_eq!(file.get(base, Reg(0)).as_i64(), 1);
    assert_eq!(file.exposed_scalar(slot), Some((address, CType::U8, 1)));

    file.set(base, Reg(0), Value::from_bool(true));
    assert!(file.get_absolute(slot).as_bool());
    assert!(file.native_scalars.is_empty());
    assert!(file.exposed_scalar_at(address as usize).is_none());
    assert!(file.is_retired_scalar_address(address as usize));
    assert!(file.live_slot_mut(slot).is_some());
    file.set_absolute(slot, Value::from_i64(512));
    assert_eq!(file.get(base, Reg(0)).as_i64(), 512);
}

#[test]
fn task_pages_and_generation_changes_follow_physical_cells() {
    let mut file = RegisterFile::new();
    let parent = file.push_frame(1);
    file.set(parent, Reg(0), Value::from_i64(255));
    let parent_address = file.expose_scalar(parent, CType::I8, 1).unwrap();
    let mut other = TaskRegisters::default();
    file.switch_task(&mut other);
    let child = file.push_frame(1);
    let slot = file.physical_slot(child);
    assert_eq!(parent, child);
    assert_ne!(slot, parent);

    file.set(child, Reg(0), Value::from_i64(999));
    assert_eq!(file.get(child, Reg(0)).as_i64(), 999);
    let address = file.expose_scalar(slot, CType::U8, 1).unwrap();
    let generation = file.get_generation(slot);
    // A native write changes only the cell. Both reads and detachment
    // must use its current value instead of the stale ordinary slot.
    assert!(
        file.native_scalars
            .get(&slot)
            .unwrap()
            .write(Value::from_i64(37))
    );
    assert_eq!(file.get(child, Reg(0)).as_i64(), 37);
    file.bump_generation(slot);
    assert_eq!(file.get_generation(slot), generation + 1);
    assert_eq!(file.get_absolute(slot).as_i64(), 37);
    assert!(file.is_retired_scalar_address(address as usize));
    assert!(file.exposed_scalar(slot).is_none());

    file.pop_frame(child);
    file.switch_task(&mut other);
    assert_eq!(file.get(parent, Reg(0)).as_i64(), -1);
    assert_eq!(
        file.exposed_scalar(parent),
        Some((parent_address, CType::I8, 1))
    );
    file.pop_frame(parent);
    assert!(file.native_scalars.is_empty());
    assert!(file.is_retired_scalar_address(parent_address as usize));
}
