//! Verification tests for the narrow dispatch return channel (T6604).

use verum_vbc::{
    interpreter::{
        DispatchResult, InterpreterError,
        return_channel::{DispatchReturnSlot, DispatchStatus, layout_metrics},
    },
    value::Value,
};

#[test]
fn narrow_return_channel_shrinks_hot_return_abi_and_preserves_all_outcomes() {
    let m = layout_metrics();
    assert_eq!(m.narrow_status_bytes, 1);
    // Current Result<DispatchResult, InterpreterError> is multi-word (>> 16 bytes)
    // and forces sret / stack spill across every indirect handler call.
    assert!(
        m.legacy_result_bytes >= 32,
        "expected legacy Result<DispatchResult, InterpreterError> to exceed register return width, got {}B",
        m.legacy_result_bytes
    );
    assert!(m.cold_slot_bytes < m.legacy_result_bytes);
    eprintln!(
        "[T6604] ABI return width: legacy Result={}B (Ok={}B, Err={}B) vs narrow DispatchStatus={}B (cold slot={}B) => {}x smaller return value",
        m.legacy_result_bytes,
        m.dispatch_result_bytes,
        m.interpreter_error_bytes,
        m.narrow_status_bytes,
        m.cold_slot_bytes,
        m.legacy_result_bytes / m.narrow_status_bytes
    );

    let mut slot = DispatchReturnSlot::new();

    // 1. Hot Continue writes nothing to the cold side-slot.
    assert_eq!(slot.record(Ok(DispatchResult::Continue)), DispatchStatus::Continue);
    assert!(slot.is_empty());
    assert!(matches!(slot.take(DispatchStatus::Continue), Ok(DispatchResult::Continue)));

    // 2. ControlFlow variants round-trip exact Values.
    for (res, expected) in [
        (DispatchResult::Return(Value::from_i64(42)), 42),
        (DispatchResult::FinalReturn(Value::from_i64(-7)), -7),
        (DispatchResult::Yield(Value::from_i64(100)), 100),
    ] {
        assert_eq!(slot.record(Ok(res)), DispatchStatus::ControlFlow);
        assert!(!slot.is_empty());
        let got = slot.take(DispatchStatus::ControlFlow).unwrap();
        assert!(slot.is_empty());
        let val = match got {
            DispatchResult::Return(v)
            | DispatchResult::FinalReturn(v)
            | DispatchResult::Yield(v) => v,
            other => panic!("unexpected variant: {other:?}"),
        };
        assert_eq!(val.try_as_i64(), Some(expected));
    }

    // 3. Rethrow round-trips cleanly.
    assert_eq!(slot.record(Ok(DispatchResult::Rethrow)), DispatchStatus::ControlFlow);
    assert!(matches!(slot.take(DispatchStatus::ControlFlow), Ok(DispatchResult::Rethrow)));

    // 4. Cold Fault preserves exact InterpreterError without truncation.
    let err = InterpreterError::DivisionByZero;
    assert_eq!(slot.record(Err(err)), DispatchStatus::Fault);
    assert!(matches!(
        slot.take(DispatchStatus::Fault),
        Err(InterpreterError::DivisionByZero)
    ));

    // 5. Negative control: empty slot on ControlFlow/Fault fails closed.
    assert!(slot.take(DispatchStatus::ControlFlow).is_err());
    assert!(slot.take(DispatchStatus::Fault).is_err());
}
