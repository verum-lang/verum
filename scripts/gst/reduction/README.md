# Checking a partial event in bounded segments

The standalone Unix crate checks one event against the definitions in
GST `f149e5ee`, `examples/partial-event/PartialEvent.lean` and
`Exact.lean`. It uses `verum-source-finite/1` and the intensional
`verum-native/1` checker. Logical row replay also uses closed
`verum-source-pi-id/1` proofs. It does not modify either verifier.

## Reproduce the wide case

From the Verum checkout, use an absolute, private `CARGO_TARGET_DIR` and
an executable temporary filesystem. The following commands qualify a
fresh local pair from the same reviewed source tree. In a deployment,
supply the two expected SHA-256 values from a trusted release independently
of the executable paths, event and replay manifest.

```sh
test -n "$CARGO_TARGET_DIR" || exit 2
cargo build --locked -p verum_source_proof --bin verum-source-replay
cargo build --locked -p verum_proof --features process --bin verum-proof
export VERUM_SOURCE_REPLAY="$CARGO_TARGET_DIR/debug/verum-source-replay"
export VERUM_NATIVE_WORKER="$CARGO_TARGET_DIR/debug/verum-proof"
export VERUM_SOURCE_SHA256="$(shasum -a 256 "$VERUM_SOURCE_REPLAY" | cut -d ' ' -f1)"
export VERUM_NATIVE_SHA256="$(shasum -a 256 "$VERUM_NATIVE_WORKER" | cut -d ' ' -f1)"
manifest=scripts/gst/reduction/Cargo.toml
cargo test --locked --manifest-path "$manifest" --test gst_reduction -- --test-threads=1
cargo build --locked --manifest-path "$manifest" --example partial_event
exe="$CARGO_TARGET_DIR/debug/examples/partial_event"
cases="$(mktemp -d)"
```

The generator reproduces `tests/test_partial_event.py`'s
`test_wide_same_value_does_not_erase_owners` applied to the final case
of GST's `examples/partial-event/fixture.json`. No GST checkout is needed.
All 256 owners emit the same atom. The original retained list runs in
reverse order. The second input removes owner 117. The third also adds
the unknown ID, which receives label 256.

```sh
python3 -B - "$cases" <<'PY'
import json, pathlib, sys
ids = [f"owner-{i}" for i in range(256)]
case = dict(id="coordinate", history="h", source="s", field="entry.name",
            projection=[0], candidates=[dict(id=i, output=["v"]) for i in ids],
            observation=["v"], retained=ids[::-1], decision=None)
for name in ("all", "missing", "extra"):
    if name == "missing":
        case["retained"].remove("owner-117")
    if name == "extra":
        case["retained"].append("unknown")
    data = json.dumps(case, sort_keys=True, separators=(",", ":")).encode()
    (pathlib.Path(sys.argv[1]) / (name + ".json")).write_bytes(data)
PY
for name in all missing extra
do
    expected=1
    if test "$name" = all
    then
        expected=0
    fi
    input="$cases/$name.json"
    proof="$cases/$name.manifest"
    status=0
    "$exe" review < "$input" > "$proof" || status=$?
    test "$status" = "$expected" || exit 2
    status=0
    "$exe" replay "$proof" < "$input" > "$proof.repeat" || status=$?
    test "$status" = "$expected" || exit 2
    cmp "$proof" "$proof.repeat" || exit 2
    status=0
    "$exe" compose "$proof" < "$input" > "$cases/$name.judgment" || status=$?
    test "$status" = "$expected" || exit 2
    test -s "$cases/$name.judgment" || exit 2
    status=0
    "$exe" compose-rows "$proof" < "$input" > "$cases/$name.logical" || status=$?
    test "$status" = "$expected" || exit 2
    test -s "$cases/$name.logical" || exit 2
done
```

| Input | SHA-256 of exact JSON bytes without final LF | Exit | Refuted IDs by segment |
| --- | --- | --- | --- |
| all | `398e9121683273ddb6d26694bff0b43be3259c196d6e05c753797e83fdf7f89a` | 0 | none |
| missing | `b5991767034711a42ea71df21e169e9772465b29e4a4b291dc8b7b67ea30d6ac` | 1 | 117 |
| extra | `acd12f28eeb2d33877ee5b7a331c7b5bc0a5142fa6642f7e074403ca52566927` | 1 | 117, 256 |

The original interned event has SHA-256
`ca47642e32e3936f91d168bba1e6af4a1dcfa4c190da3f23b08491ebee647d7f`.
The three slot intervals start at 0, 96 and 192. Their last exclusive
endpoint is 256, 256 or 257 respectively. ID 117 is local constructor
21 in the second segment and ID 256 is constructor 64 in the third.
A missing segment, a changed input byte or a mismatched verifier gives
exit 2, with no verdict. A manifest records one witness per refuted
segment. It need not enumerate every violation inside that segment.

The reference replay used GST `8181b98ee035aa449d89b62548a47250b2415b5aa02695fed0545ffca06fb6f3`.
The three events yielded 3, 2 and 1 accepted universal judgments and
0, 1 and 2 accepted concrete false instances respectively. The `extra`
input consumed the following half-open ranges.

| Segment | Slot indices | Candidate indices | Retained indices | Counterexample |
| --- | --- | --- | --- | --- |
| 0 | [0, 96) | [0, 96) | [0, 96) | none |
| 1 | [96, 192) | [96, 192) | [96, 191) | 21 |
| 2 | [192, 257) | [192, 256) | [191, 256) | 64 |

| GST reference file | SHA-256 |
| --- | --- |
| `examples/partial-event/PartialEvent.lean` | `af945e23032dbfd611574fcdd98c9983e385876580c98a2d5cf7ded60ab0da8c` |
| `examples/partial-event/Exact.lean` | `ffa404a2b87e54cd70c82468c69f9a7000ffab7319a8f2bf6ac13df19c7334b3` |
| `examples/partial-event/fixture.json` | `5f5260eca8db1be23102dc63c464e500dd1e978a12568b329ae5781cc257b2e4` |
| `tests/test_partial_event.py` | `c4b22f115708798291d1d9733f950f8efea3dcde645f02d93c600ffba60a6aab` |
| `tools/check_partial_event.py` | `5d811043c18e5e2a118dd3de2f1f7919617b22475c9fb1cc0e615c0ed0ad9440` |

## Statement and trust boundary

`Case::parse` reads one non-service JSON case. The required keys are
`id`, `history`, `source`, `projection`, `candidates`, `observation`,
`retained` and `decision`. The optional `field` selects field-only scope.
Outputs are nonempty arrays of strings. Observation and decision may
be null. A field event uses projection `[0]` and one-coordinate candidate
outputs and observation. Input names and atoms never become program text.
The decoder assigns candidate IDs in input order followed by new retained
IDs, rejects duplicates and enumerates retained IDs in canonical order.
It reads coordinates as integers. `-0` and `0` denote the same position
and cannot both occur in one projection. Their original byte strings
still produce distinct input digests. Decimal and exponent forms fail.
Atoms use a separate dictionary. History and source bind the input bytes
without breaking ties. The lower-level `Event::plan` accepts interned
unsigned 64-bit values directly, including sparse IDs, missing coordinates,
empty lists and repeated positions. Both ID lists must be strictly increasing.

The planner merges the entire ID union in order. Every slot owns either
one candidate or no candidate, and at most one retained ID. For each slot
the generated Verum function computes

```text
survives = present && (!observed || projected_coordinates_agree)
exact    = kept == survives
allowed  = !decided || (observed && !field_only
           && (!required || survives) && (!survives || full_outputs_agree))
valid    = exact && allowed
```

Each coordinate is a table of atom constructors, with a distinct gap
constructor. Verum matches the selected value against the observation
or decision constructor. Full comparisons include padding to the longest
candidate or decision, so a proper prefix cannot pass. An unknown retained
ID has no candidate and violates `exact`. For a decision the required
slot is the first retained owner, or the first slot if none was retained.
Under `exact`, a compatible candidate exists precisely when some ID was
retained. Checking that single owner therefore suffices for existence.
Every survivor must still agree with the entire decision. A synthetic
empty slot preserves the existence test when both lists are empty.

For each segment the consumer rebuilds the complete closed target from
the tables independently of source elaboration. This includes the carrier
identities and constructor counts, function body, lexical bindings, contract
and quantified owner index. The positive judgment proves the predicate
equals true for every owner. A rejected universal proof alone is
insufficient. A negative segment requires a separate admitted judgment
that the same predicate equals false at an in-range owner. Both kinds of
evidence pass an independent native process. `Plan::request` exposes the
source, and `Plan::evidence` exposes the report, judgment or counterexample
and actual worker ceilings for a single segment.

### Concrete column dictionaries

The [column test](tests/columns/mod.rs) inspects two events produced by
`Event::plan` and checked by `Plan::evidence`. Both have five candidate
IDs in order, one projection at index zero, observation `[9]` and a
single retained candidate at ID 2. Its output equals the proposed
decision, either `[9,0]` or `[9]`. The other outputs are `[]`, `[0]`,
`[2,9]` and `[2,18446744073709551615]`. The second decision therefore
needs a gap at index one. In both events the two full columns have
equally many tags with different meanings.

For each column the test reads the emitted declaration in source order
and recovers the actual row and target tables from the admitted predicate.
It independently constructs the set of supported atoms from the original
outputs, the target, the gap and a present zero. The test binds these
values to a common finite type for the event. The [native proofs](tests/columns/proof.rs)
check four universal equations by finite induction and one closed equation.

| Domain | Equation | Changed claim |
| --- | --- | --- |
| Supported atoms | Decoding after encoding recovers the atom. | Decode with the neighboring dictionary. |
| All owners | The stored tag equals the encoding of the original coordinate. | Swap two different owner values. |
| All owners | Decoding the stored tag recovers the original coordinate. | Replace a gap with a present zero. |
| All tags | The comparison arm selects precisely the decoded target. | Change the decision coordinate. |
| Selected tag | The unique true arm names the encoding of the target. | Use a different target. |

Each universal proof is also applied to an entry where the changed
claim disagrees after reduction. Across the four dictionaries this gives
16 universal and 20 concrete checks. For each, both copies of the type
are changed together while keeping the proof fixed. The negative control
requires a type mismatch. With `VERUM_LEAN_REPLAY` set, the same 36 pairs
must also pass the independent Lean checker. Use the pinned workers from
the reproduction steps above and a built [Lean checker](../../../verification/external/lean/README.md).

```sh
export VERUM_LEAN_REPLAY="$PWD/verification/external/lean/.lake/build/bin/verum_replay_checker"
cargo test --locked --manifest-path "$manifest" --test gst_reduction columns:: -- --test-threads=1
```

These are concrete checks of the data used by
[columns_iff](../../../crates/verum_source_proof/tests/gst_columns/columns_iff.vr).
The host still maps source labels and input coordinates to constructors.
This test does not instantiate the general theorem, prove correctness
of the Rust encoder for other events or change the production verdict.

## From a finite certificate to logical rows

[`Plan::replay_rows`](src/rows.rs) adds a separate native judgment for
each segment of an existing manifest. The library caller supplies the
pinned pair, the manifest, a byte limit for each additional judgment
and an observer. The ordinary `review`, `replay` and `compose` commands
keep their existing contracts.

Write `S(k)` for a pair of proofs at local owner `k`. The first proves
presence. The second proves projection agreement under the assumption
that an observation exists. `Row(k)` is the following proposition over
the five actual table reads. The observation, decision and field tags
come from the event.

```text
S(k)   = (present(k) = true) ∧ (observed = true → matched(k) = true)
Row(k) = ((kept(k) = true) ↔ S(k)) ∧
         (decided = true →
           observed = true ∧ field_only = false ∧
           (required(k) = true → S(k)) ∧
           (S(k) → full(k) = true))
```

The [rule loader](src/rows/proofs.rs) reads the closed
[`live_iff`](src/rows/live_iff.vr),
[`true_row`](../../../crates/verum_source_proof/tests/gst_merged/true_row.vr)
and [`false_row`](../../../crates/verum_source_proof/tests/gst_merged/false_row.vr)
sources embedded at build time. It checks the declaration, source hash,
empty imports and pinned full type for each rule and admits each proof
in the native process. `live_iff` proves that the computed survival bit
equals true precisely when `S(k)` holds. It handles an absent observation
without requiring a successful comparison.

The [application](src/rows/terms.rs) supplies the finite Boolean carrier,
case eliminator and selector equations. It embeds the original proof
unchanged at its original type. A universal certificate yields
`∀ k : Owner, Row(k)`. An admitted false instance at `k` yields
`Row(k) → Void`. The latter is a proof of a local refutation. A rejected
universal certificate alone cannot discharge that premise.

The observer receives the original segment and finite judgment, the new
judgment and its native report after the new proof passes. Observing a
prefix never licenses a verdict. Only a complete replay returns
`Checked`. A caller may tighten the per-judgment byte limit. Passing
`verum_proof::admission::MAX_BYTES` uses the standard ceiling. Exceeding
the smaller of the two limits returns `Error::Exhausted("row_bytes")`.
The independent node, depth and process limits remain in force.

This establishes the row logic over the reconstructed tables. The
[general event theorem](../../../docs/architecture/gst-quick-iff.md)
also needs proofs that those reads represent the original retained IDs,
candidates, projection, full comparison and global anchor. The Rust
reconstruction checks the encoding and intervals. The new terms do not
prove the intern table, sorting, merge, partition or correspondence to
Lean for arbitrary events.

The [row tests](tests/rows.rs) check all nine logical statements for
the three wide cases above. Each statement retains the field restriction
even though these events supply no decision. Each control inverts
the required projection match in both directions of exactness. The
three local refutations also move the witness to a neighbouring owner.
The opt-in Lean replay regenerates the terms and checks both the original
and changed claims. From the same shell, using the
[independent checker](../../../verification/external/lean/README.md),
run

```sh
cargo test --locked --manifest-path "$manifest" --test rows -- --test-threads=1
export VERUM_LEAN_REPLAY="$PWD/verification/external/lean/.lake/build/bin/verum_replay_checker"
cargo test --locked --manifest-path "$manifest" --test rows -- --ignored --test-threads=1
```

To save the native evidence, run the ordinary test with an empty
directory whose path is absolute.

```sh
rows="$(mktemp -d)"
VERUM_GST_ROW_EXPORT="$rows" cargo test --locked --manifest-path "$manifest" --test rows -- --test-threads=1
```

The [test exporter](tests/support/export.rs) writes one
`verum-gst-row-pairs/1` file per case and segment. Each file records
the exact case in `input_json`, the manifest, the segment, the original
finite certificate in `finite`, the derived judgment in `original` and
its native report. The `substitutions` array pairs each altered judgment
with the corresponding rejection. Its proof term stays fixed while the
statement and claimed type both change. The exporter writes
`index.json` last, after replaying all three manifests, with the SHA-256
of each of the nine files. An incomplete directory cannot serve as a
review bundle. The index checks file integrity only. Acceptance still
requires replay against the original case and independently pinned workers.

## One closed statement for the whole event

`compose MANIFEST` rereads the event on stdin, recomputes the complete
manifest and submits a new closed judgment to the native worker. It
writes that judgment to stdout after acceptance. For a valid input,
this proves that the dispatched predicate holds for every value of the
disjoint sum of segment types. For an invalid input it proves falsity
at the first reported pair of segment and local index. The sum still
contains the predicates of all segments. A consumer must check the
actual type against the expected event before interpreting the result.
A proof of falsity at one position does not establish the first such
position without checking the manifest and the earlier evidence.

The frontend also reconstructs the boundaries, owners and tables a
second way from the input. This catches disagreements between the
implementations. The Rust decoder and the correspondence between
input, statement and GST specification remain trust boundaries. See
[the separate parametric proof](../../../docs/architecture/gst-quick-iff.md).
The finite check does not authenticate forecasts or cover service responses
or compiled execution.

`Composition::shared_predicates()` returns zero for the three reference
cases above. If a positive judgment would exceed the 1 MiB admission limit,
the producer first checks that each dispatch predicate is structurally
identical to the definition in its local proof. It then binds each predicate
once in an outer `let` and uses typed references in both places. Only the
proof term changes. The statement, claimed type and manifest stay fixed.
The 256-owner test with an observation and a decision shares four predicates
across four 64-slot blocks. Redirecting one reference to an adjacent block
fails native checking.

When two copies of the predicates alone exceed the byte budget, or
sharing the proof leaves the complete judgment too large, the encoder
also shares repeated values **within** each table. It admits only
closed nullary constructors with a closed enumeration motive and a
variable scrutinee for this transformation. A table with `k` repeated
constructors binds those values once, shifts the owner by `k` and uses
the corresponding local variable in every repeated arm. Singleton arms
stay literal. Each owner still has a separate arm in its original position.
Here the statement and claimed type both use the compact table syntax.
The manifest and each original segment judgment are unchanged.

Each compact predicate names its closed owner enumeration once. Its
parameter and table motives refer back to the same type. A motive
beneath `d` binders and `k` new cell bindings uses index `d+k`. All
the previous variables stay inside their original predicate lambda.

The typed tests use one projected coordinate and one full-output
decision. With 768 owners the global judgment occupies 737,498 bytes.
With 1,024 owners it occupies 982,190 bytes. The independent replay
expands the shared domains and 80 tables in the larger case, then
checks all 5,120 cells against the original segment judgments. Lean
checks both sums and rejects both opposite claims. A second test
alternates two values and removes the final surviving owner from the
retained list. For 768 and 1,024 owners the only counterexamples are
respectively (11, 63) and (15, 63), using zero-based block and slot
numbers. The test reconstructs 3,840 and 5,120 table cells. Both
checkers must accept the counterexample and reject the same term
at slot 62, at slot 63 in the preceding block and with the result
reversed. Each of those controls requires a type mismatch. The same
one-coordinate decision with 1,536 equal owners fits the individual
checks but exceeds the global byte limit. These sizes depend on
the inputs, alphabet and evidence shape.

The producer selects the encoding before the single global admission.
The same byte, node, depth and process limits apply. Exhaustion yields no
global verdict, even when all individual segments passed. Sharing does
not guarantee a bound on normalization time in another checker.

To independently check the segment proofs and target mutations, build
[the Lean checker](../../../verification/external/lean/README.md) and
retain the worker paths and hashes above.

```sh
export VERUM_LEAN_REPLAY="$PWD/verification/external/lean/.lake/build/bin/verum_replay_checker"
cargo test --locked --manifest-path "$manifest" --test lean_segments -- --include-ignored --test-threads=1
```

## From the Boolean sum to a single logical statement

[`Plan::compose_rows`](src/rows/terms/sum.rs) first runs `Plan::compose`
on the entire input and the supplied manifest. It embeds that exact
closed proof and its complete type as an argument of a second proof.
The result exposes both judgments and both native reports through
`RowComposition`. The example's `compose` command exports the Boolean
judgment. Use `compose-rows MANIFEST` with the same input bytes and worker
pins to export its logical consequence. It repeats the entire admission
and emits the stronger judgment only after native checking. Exit 1 carries
a checked refutation. Exit 2 means no verdict, even if the smaller
Boolean judgment passed separately. Discard any output on exit 2.

For the manifest-specific sum type `U`, the function `R : U → Type`
eliminates each injection `C_j(k)` to the proposition `Row(k)` over
segment `j` defined above. It records every segment in both outcomes.

* A universal Boolean proof yields `∀ u : U, R(u)`. The induction arm for
  `j` applies the Boolean proof at `C_j(k)`. The logical rule then reads
  the five tables reconstructed from the event for that same owner.
* A checked false instance yields `R(C_j(k)) → Void` at the first
  reported witness. In both wide negative cases this is `C_1(21)`.
  The extra ID at `C_2(64)` still occurs in the tables. Its separate
  refutation belongs to the segment replay.

The [tests](tests/rows/sum.rs) pin all logical arms and reconstruct
the outer statement with the actual manifest digest. They compare the
embedded proof and domain directly with the Boolean composition. Native
and Lean controls invert the required match, swap the two equal-width
induction arms, and move each refutation to the preceding retained owner.
To reproduce the three sums and print the byte sizes and SHA-256 values
of the three original judgments and four controls, use the pinned
environment and Lean executable from the preceding sections.

```sh
cargo test --locked --manifest-path "$manifest" --test rows sum:: -- --include-ignored --test-threads=1 --nocapture
```

The reference pair produces 898,677 bytes for `all`, 411,235 for
`missing` and 412,627 for `extra`. The sum name depends on the
manifest, so its hash reflects the selected checker pair. Tests pin
all three ordered sets of logical branches independently of that name.

The logical tables share repeated cell values and the local owner
domain as in the Boolean encoder. Each occurrence of the original
Boolean composition remains unchanged. The new judgment has its own
byte limit, capped at 1 MiB. The encoder charges disjoint subterms
as it accumulates arms, then checks the exact encoded length before
admission. Insufficient space returns
`Error::Exhausted("row_composition_bytes")`. In the 768-owner case
with a one-coordinate decision, the Boolean composition passes and
the logical sum exceeds this limit. The new proposition still concerns the sum
of the reconstructed tables. Proving the candidate-list predicate
`Valid` requires the coverage, indexing and comparison links above.

## Replay and limits

The untrusted `verum-gst-partial-event/1` manifest binds raw case bytes
(when supplied), the interned event, worker digests, both profiles, the
linked elaborator and checker, and an ordered segment list. Each segment
contains half-open slot, candidate and retained intervals, ordinal,
endpoint IDs, SHA-256 values for the exact source, request, statement and
judgment, and an explicit null or local counterexample index. Replay
derives all boundaries and targets afresh and reruns both workers for each
segment. Only a complete match yields `Checked`. No stored verdict, progress
counter or selected witness authorizes acceptance.

Each executable is copied into a private directory and matched against its
configured digest before execution. The linked elaborator and native checker
identities must match the reports. These reference values identify the
qualified development pair. Executable hashes vary by platform and build.

| Component | Digest |
| --- | --- |
| Source worker SHA-256 | `ae3fd4983e3a7b2488367bd431276a39a91579da400b22bd38f2d303e12d3b78` |
| Native worker SHA-256 | `0c1c28414c9242119abd835d6b457adf521a791b8ab1976b845785f62b38738d` |
| Elaborator SHA-256 | `92ff0990f146e2c7cd060cb14566950e9cb7b82013daade75ca574d69d7a43e2` |
| Checker BLAKE3 | `53c3974f777420cffe589713fac26db4bf989c2329253b9a49088117f33d3869` |

The CLI bounds each input at 8 MiB. The planner allows 1,048,576 atoms
in total, 32 positions and 32 comparison columns. Count projected columns
when observed and full-width columns when a decision exists. Each segment
uses at most 96 slots and at most 128 slot-column cells, with at most
1,024 segments. The standard worker policies apply separately to every
call, including a 1 MiB native admission budget, 65,536 nodes, depth 128,
3 CPU seconds and 5 seconds wall time. A budget failure, absent witness,
interrupted process or unsupported request yields no mathematical result.
