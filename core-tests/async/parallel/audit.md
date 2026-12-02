# Collection helpers in core.async.parallel

The module processes owned list elements in input order. The worker count is
a scheduling hint. The full standard-library checker accepts the module.

| Operation | Checked interpreter behavior |
|---|---|
| `parallel_map` | Calls the mapper once per input and preserves input order. The result owns every returned element. |
| `parallel_filter_map` | Keeps the payload of each `Some` in order. A mapper returning only `None` can declare its result as `Maybe<Int>`. |
| `parallel_for_each` | Calls a synchronous visitor once per element. A move-captured `Shared<AtomicInt>` observes visits across the call. |
| `parallel_reduce` | Consumes the owned iterator and reduces left to right. An empty list returns `None` and a singleton returns its element. |
| `parallel_scan_exclusive` | Runs the Blelloch exclusive scan on an empty list or a power-of-two length and rejects other lengths. |

The eight properties in `property_test.vr` cover map length and order,
worker-count invariance, reductions, filtering, and scans against addition
and maximum reference implementations. The ownership regression also covers
independent reference counts, affine inputs and a result borrowing an
external argument. Two type-check failures pin attempts to return references
to a function's own local through its callback.
[vcs/specs/core/async](../../../vcs/specs/core/async)

## Remaining coverage

The original unit, property and integration sources retain their callback
syntax. Four unit cases require compiler or interpreter work. Three use
mutable stack captures whose shared-cell lifecycle is tracked in T2867.
VBC argument inference rejects the unannotated `|_x| Maybe.None` in the
fourth case. In the integration file a visitor that pushes into a captured
list lacks a proved synchronous callable, and a mutable scalar capture
hits the same lifecycle restriction. The map/filter/reduce pipeline and
scan integration cases execute in both the source-built and restored VBC.

The native-compiled path has a separate validation requirement.
