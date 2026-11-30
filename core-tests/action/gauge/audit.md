# Gauge conformance

`unit_test.vr` exercises the five public operations in `core.action.gauge`.
Its 15 cases cover identity, individual primitives, composition, absorption
of adjacent observations, gauge equivalence and idempotence. Every case is
active. The assertions use the public `Enactment` step queries.

`vcs/specs/core/action/primitives_compose.vr` exercises the same operations
through public imports. It distinguishes adjacent observations from observations
separated by a proof, checks negative and out-of-bounds indices, and follows
the normalized sequence through the audit verifier.

The T3738 runtime check ran the source-generated VBC module, its validated
serialized form and a linked native program. The selected source definitions
included the real `List` and `Text` storage, clone and destruction paths.
Changing the expected middle primitive from a proof to an observation caused
a runtime assertion in each execution path.
