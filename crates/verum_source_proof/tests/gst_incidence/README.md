# GST finite incidence

The target is `goal:strata:incidence` at GST revision
`26c7e2af85b82c6e0dd23e3cbcc9dd1a6f0793e4d4be29517a10021477a0325f`.
The reference `tests/Incidence.lean` has SHA-256
`64922581b4f2bbfb694da34d2d6fc5492b347d8e19e757e7b82b4842ab646aef`.

## Replay

From the Verum root with a private Cargo target, run the self-contained tests.

```sh
cargo test --locked -j1 -p verum_source_proof --test gst_incidence -- --test-threads=1
```

For a local GST checkout, also check the source data against the frozen captures.

```sh
GST_INCIDENCE_ROOT=/path/to/gst cargo test --locked -j1 -p verum_source_proof \
    --test gst_incidence -- --test-threads=1 --nocapture
```

The full command includes `printed_coordinates_and_ordered_lines_are_independently_bound`,
which prints `GST incidence captures and source hashes match 26c7e2af` only
after successful comparison. The check reads five files by content hash
(the Lean reference, `tools/check_incidence.py`, V.17 and both tomography
articles) and pins the incidence mutation block in `tests/test_scope_binding.py`.
It checks the exact words, offsets and keyed rows in the articles. Other
sections of the Python tests can change independently. No external code is run.
A new data revision requires reviewing the inputs and expected counterexamples
before updating the pins.

## What the checker sees

The Rust test sends ordinary `verum-source-finite/1` requests to the bounded
source worker. Each accepted contract has an explicit postcondition and no
precondition. The test replays the resulting closed judgment with the native
checker and checks each argument domain. A false contract must fail with
`type_mismatch` and supply a separately replayable counterexample. The suite
also deletes an induction branch while leaving the statement intact.

* `model.vr` defines the seven indices and three ordered positions. Two
  inverse laws relate indices to nonzero words. The XOR and cyclic laws
  inspect every slot of every line. A separate check relates the seven
  characteristic functions to all 49 point/line incidences. The collinearity
  check covers 343 ordered triples with a distinctness guard.
* The data adapter in `../gst_incidence.rs` checks canonical literals and
  complete row keys before emitting constructor terms. Word 7 is legal,
  index 7 is rejected. Ordered projections in the reference are independent
  of the model's selectors. The six GST mutations change the printed
  coordinates, line 4, and the words and second offset in each language.
* The tests append `pairs.vr` to `model.vr`. The seven-mark counter is
  compared with binary addition over all 128 input patterns. Counts check
  unique joins, unique intersections and four separators. Position zero
  uses the last printed line. The pole is the XOR word, with its index
  decoded on distinct endpoints.
* An unordered pair is represented by its start and one of three short
  cyclic distances. `edges` checks both orientations for all 49 endpoint
  combinations, with zero representatives on loops and exactly one on
  distinct endpoints. This gives 21 representatives. `one_per_distance`
  checks that each pole occurs once at each distance. The three
  `compare_*` contracts split the first distance, each checking all
  147 combinations of the two starts and the second distance.

The native judgments establish these finite source predicates. The mapping
to Lean's sorted endpoints, the extraction of article data and the
composition of independently checked claims remain explicit review steps.
General dependent finite types, cross-foundation equivalence and empirical
claims about tomography are outside this test.
