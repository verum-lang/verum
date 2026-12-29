//! A carrier is immutable once published, including across reset and eviction.
use super::InterpreterState;
use crate::{VbcModule, value::Value};

#[test]
fn reject_a_slot_that_resolves_to_another_payload() {
    let mut state = InterpreterState::new(VbcModule::new("test".into()).into());
    let wrong = Value::from_i64(i64::MIN);
    state.word_results.insert(i64::MAX, wrong);
    let corrected = state.wide_word(i64::MAX).unwrap();
    assert_eq!(corrected.try_as_i64(), Some(i64::MAX));
    assert_eq!(wrong.try_as_i64(), Some(i64::MIN));
    assert_eq!(state.wide_word(i64::MAX).unwrap().bits(), corrected.bits());
    state.reset();
    assert!(state.word_results.is_empty());
    assert_ne!(state.wide_word(i64::MAX).unwrap().bits(), corrected.bits());
    assert_eq!(corrected.try_as_i64(), Some(i64::MAX));
}

#[test]
fn saturated_index_never_overwrites_a_published_word_or_confuses_high_bits() {
    let mut state = InterpreterState::new(VbcModule::new("test".into()).into());
    let first = state.wide_word(i64::MIN).unwrap();
    for i in 1..=2048 {
        let n = i64::MIN | (i << 48);
        assert_eq!(state.wide_word(n).unwrap().try_as_i64(), Some(n));
    }
    assert_eq!(state.word_results.len(), 1024);
    assert_eq!(state.wide_word(i64::MIN).unwrap().bits(), first.bits());
    assert_eq!(first.try_as_i64(), Some(i64::MIN));
}

#[test]
fn exhausted_word_table_preserves_hits_and_does_not_publish_failed_replacements() {
    use crate::{interpreter::InterpreterError, value::BoxedIntegerCapacityGuard};
    let mut state = InterpreterState::new(VbcModule::new("exhaustion".into()).into());
    let issued = state.wide_word(i64::MIN).unwrap();
    state.word_results.insert(i64::MAX, issued);
    {
        let _limit = BoxedIntegerCapacityGuard::with_max_entries(0, 0);
        // A cached hit must not consume a new slot. Both a miss and a stale
        // cache entry need a fresh representation before publication.
        assert_eq!(state.wide_word(i64::MIN).unwrap().bits(), issued.bits());
        for word in [i64::MAX - 1, i64::MAX] {
            assert!(matches!(
                state.wide_word(word),
                Err(InterpreterError::OutOfMemory { .. })
            ));
        }
        assert_eq!(state.word_results.len(), 2);
        assert_eq!(state.word_results[&i64::MAX].bits(), issued.bits());
        assert_eq!(issued.try_as_i64(), Some(i64::MIN));
    }
    let replacement = state.wide_word(i64::MAX).unwrap();
    assert_eq!(replacement.try_as_i64(), Some(i64::MAX));
    assert_eq!(state.word_results[&i64::MAX].bits(), replacement.bits());
    assert_eq!(issued.try_as_i64(), Some(i64::MIN));
}
