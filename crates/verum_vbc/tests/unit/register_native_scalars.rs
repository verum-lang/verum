use super::{Reg, RegisterFile, TaskRegisters, Value};
use crate::module::CType;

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
