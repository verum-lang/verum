# PanicFence conformance

`panic_safe(future)` owns the future in place. Each call to `poll` uses the caller's context. A pending poll leaves the fence pollable. A ready value or an inner panic completes it. Polling a completed fence raises `PanicFence polled after completion` before entering the inner poll.

| Check | Observed result |
|---|---|
| Unit | A ready future preserves its integer or text value. A pending future stays pending across repeated polls. |
| Property | Integers across zero, empty text and Unicode text survive a round trip through the fence. |
| Integration | A caller classifies success and reads the message of an inner panic. Values from independent ready futures sum to 15. |
| Regression | A second poll after success reports the fence's terminal diagnostic. |

All four test files executed against the checked source and again after validated bytecode deserialization. The native backend awaits a separate run of this suite.

The [lifecycle test](../../../vcs/specs/core/async/panic_fence_lifecycle.vr) also covers a transition from pending to ready, a located panic with its original message and coordinates, and a second poll after that panic. A ready result can borrow the inner future or the caller's waker. Each of three affine inputs is destroyed exactly once at fence destruction, covering pending, ready and panicked states.

Two independently checked clients reject a result that outlives the [local future](../../../vcs/specs/core/async/panic_fence_local_loan.vr) or the [local polling context](../../../vcs/specs/core/async/panic_fence_local_context.vr) with E312.
