//! Literal lifetime belongs to the interpreter. A value-table index by itself
//! does not identify the module constant.
use super::{Constant, InterpreterState, Value, load_constant};
use crate::{VbcModule, value::ValueTableUsage};

#[test]
fn repeated_pool_reads_issue_one_handle_for_each_wide_word() {
    let mut module = VbcModule::new("wide".into());
    let small = module.add_constant(Constant::Int(7));
    let high = module.add_constant(Constant::Int(i64::MAX));
    let low = module.add_constant(Constant::Int(i64::MIN));
    let mut state = InterpreterState::new(module.into());
    let before = ValueTableUsage::current_thread();
    assert_eq!(load_constant(&mut state, small).unwrap().as_i64(), 7);
    assert!(state.literal_cache.is_empty());
    let a = load_constant(&mut state, high).unwrap();
    let b = load_constant(&mut state, low).unwrap();
    for _ in 0..1024 {
        assert_eq!(load_constant(&mut state, high).unwrap().bits(), a.bits());
        assert_eq!(load_constant(&mut state, low).unwrap().bits(), b.bits());
    }
    let after = ValueTableUsage::current_thread();
    assert_eq!(after.boxed_i64.entries, before.boxed_i64.entries + 2);
    assert_eq!(a.try_as_i64(), Some(i64::MAX));
    assert_eq!(b.try_as_i64(), Some(i64::MIN));
    state.reset();
    assert!(state.literal_cache.is_empty());
    assert_ne!(load_constant(&mut state, high).unwrap().bits(), a.bits());
}

#[test]
fn reject_a_handle_bound_to_another_word_without_mutating_that_value() {
    let mut module = VbcModule::new("mismatch".into());
    let id = module.add_constant(Constant::Int(i64::MIN));
    let mut state = InterpreterState::new(module.into());
    let wrong = Value::from_i64(i64::MAX);
    state.literal_cache.resize(id.0 as usize + 1, Some(wrong));
    let restored = load_constant(&mut state, id).unwrap();
    assert_eq!(restored.try_as_i64(), Some(i64::MIN));
    assert_eq!(wrong.try_as_i64(), Some(i64::MAX));
    assert_eq!(
        load_constant(&mut state, id).unwrap().bits(),
        restored.bits()
    );
}
