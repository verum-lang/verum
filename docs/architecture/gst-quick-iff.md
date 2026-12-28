# GST partial events and the quick check

GST asks when a fast check is equivalent to validity of an event. The
[list proof](../../crates/verum_source_proof/tests/gst_quick/quick_iff.vr)
answers that question for canonical lists under explicit local laws.
The [owner proof](../../crates/verum_source_proof/tests/gst_anchor/segmented_iff.vr)
relates a check on each merged slot to a global decision policy.
[Coverage](../../crates/verum_source_proof/tests/gst_partition/partition_iff.vr)
then lets us quantify over the local slots of each segment. The
[merge proof](../../crates/verum_source_proof/tests/gst_merged/source.rs)
relates these rows to candidate-level validity given an explicit slot
relation. A [refutation](../../crates/verum_source_proof/tests/gst_merged/failed_event.vr)
uses the failing bit at one local index. The same graph relates success
at every position to validity in both directions. Applying these rules
to generated certificates still requires evidence about the particular
merge and its encoded predicates.

## Reference

The reference is GST revision
`ec4632b6b9ffa040183ab80e29060126b60b0c4790ccc87db40d2cf51fef480b`.
The two Lean files have identical bytes at
`f149e5eedb4a606500a895b24fdf99e83b021effbc163e0962b5133447c02481`,
`8181b98ee035aa449d89b62548a47250b2415b5aa02695fed0545ffca06fb6f3`,
`6b3a4c5e4a47abb811f610df0f8553fd2024c2cc6127e52c95c949924bbfc6fc`
and `59916793f592bfe9b915abd9bbafc46db081269b8bb8827f2e07f3e05bed17a9`.

| File in GST | SHA-256 |
| --- | --- |
| `examples/partial-event/PartialEvent.lean` | `af945e23032dbfd611574fcdd98c9983e385876580c98a2d5cf7ded60ab0da8c` |
| `examples/partial-event/Exact.lean` | `ffa404a2b87e54cd70c82468c69f9a7000ffab7319a8f2bf6ac13df19c7334b3` |
| `examples/partial-event/fixture.json` | `5f5260eca8db1be23102dc63c464e500dd1e978a12568b329ae5781cc257b2e4` |
| `tests/test_partial_event.py` | `c4b22f115708798291d1d9733f950f8efea3dcde645f02d93c600ffba60a6aab` |
| `tools/check_partial_event.py` | `5d811043c18e5e2a118dd3de2f1f7919617b22475c9fb1cc0e615c0ed0ad9440` |

The Verum tests use their own source fixtures. To check the original GST
theorems separately, set `GST_ROOT` to the local GST repository with this
commit. Read both files from the commit in order. `Exact.lean` uses the
definitions in `PartialEvent.lean` in the same Lean input.

```sh
(
  set -eu
  rev=ec4632b6b9ffa040183ab80e29060126b60b0c4790ccc87db40d2cf51fef480b
  lean="${GST_LEAN_BIN:-$(ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 elan which lean)}"
  "$lean" --version | grep -F "4.35.0,"
  law="$(git -C "$GST_ROOT" show "${rev}:examples/partial-event/PartialEvent.lean")"
  exact="$(git -C "$GST_ROOT" show "${rev}:examples/partial-event/Exact.lean")"
  printf '%s\n%s\n' "$law" "$exact" | "$lean" -DwarningAsError=true -j1 --stdin
)
```

The expected axiom reports include `GST.PartialEvent.quickIff`, `accept`
and `reject`, each with no axioms. This run checks the original Lean
statements. The independent replay below checks Verum certificates.

## List theorem

Fix a candidate list `ps`, retained IDs `ids`, a key and a lower bound
`lo`. GST uses natural IDs, `lo = 0`, and successor for the next bound.
Write `kept(i)` for membership of an ID in the retained list and `fits(p)`
for compatibility at this event. The two clauses of `Exact` are

```text
(∀ p ∈ ps, (∃ j ∈ ids, j = key(p)) ↔ fits(p))
∧ (∀ i ∈ ids, ∃ q ∈ ps, key(q) = i).
```

The first clause permits a separate witness for each compatible candidate.
The second rules out invented IDs. Membership alone cannot detect
permutations or multiplicity. For example, [0, 1] and [1, 0] have the
same members, as do [0] and [0, 0]. Both input lists must pass their own
order check.

[check_exact](../../crates/verum_source_proof/tests/gst_quick/check_exact.vr)
proves `wanted(ps) = ids ↔ Exact` for arbitrary lengths. The proof uses
these steps.

1. Apply `strict_order` to candidates with their keys, and to IDs with
   the identity key. The tail after a head with key `i` starts at
   `next(i)`. The local bound rules and induction imply that this lower
   bound holds for **every** tail member. Transitivity, `i ≤ next(i)`
   and the impossibility of `next(i) ≤ i` give strict asymmetry.
2. [exact_for_sorted](../../crates/verum_source_proof/tests/gst_unique_ids/exact_for_sorted.vr)
   derives uniqueness on the candidate list and uses it to transport
   compatibility between witnesses with the same key. Thus `Exact` is
   equivalent to membership of an ID exactly when some compatible candidate
   has that ID.
3. The empty, keep and drop equations of `wanted` yield the same membership
   characterization by induction. Replacing `ids` by `wanted(ps)` proves
   the forward implication.
4. In the reverse direction `wanted_increasing` gives the order of the
   computed IDs. The two membership implications now let
   `ordered_extensional` identify them with the submitted ordered list.

The [quick_iff](../../crates/verum_source_proof/tests/gst_quick/quick_iff.vr)
root takes the Boolean conjunction of the two order checks equal to the
true bit. It derives both premises for `check_exact`. For candidates the
proof needs only `bound` and `suffix` to extract consequences of successful
ordering. For IDs it also uses `id_base` and `build` to construct an order
proof for the computed list. A candidate order check that always fails
would satisfy the two extraction laws vacuously. Applying the root requires
an actual proof of canonicality. Relating this premise to GST requires
the recursive order tests on the two inputs at lower bound zero.

Options use a presence bit and a payload. For a false bit the payload is
arbitrary. GST's `Event.observed` projects a present observation once.
The Verum statement takes the original output as `observation` and applies
the same `project` to it and to each candidate output.

| Source expression | Verum interpretation |
| --- | --- |
| `Compatible` | `seen = yes → project(positions, out(p)) = project(positions, observation)` |
| `Permitted` | `active = yes → seen = yes ∧ (∃ p ∈ ps, fits(p)) ∧ (∀ p ∈ ps, fits(p) → out(p) = decision)` |
| Field-only rule | `field_only = yes → active = no` |
| `Valid` | `Exact ∧ (Permitted ∧ field-only rule)` |

Thus an absent observation makes every candidate compatible and precludes a
confirmed output. An empty set of survivors cannot confirm by vacuous
unanimity. Agreement concerns complete outputs even when eligibility depends
on just a projection. A field-only event precludes a full decision even if
all candidates agree.

Let `A` be `wanted(ps) = ids`, `E` be `Exact`, and `S` be the conjunction
of `Permitted` and the field-only rule. `D(P)` models a decision with a bit
`read` and an eliminator. Its branches provide a proof of `P` together with
the true tag, or a refutation of `P` together with the false tag.
The result includes witnesses of both decision types and a law for
**every** pair of decisions.

```text
(∃ d₀ ∈ D(A), ∃ g₀ ∈ D(S),
  ∀ d ∈ D(A), ∀ g ∈ D(S),
    (join(read(A,d), read(S,g)) = yes) ↔ (E ∧ S)).
```

Equality on ID lists supplies the first decision.
[decide_rows](../../crates/verum_source_proof/tests/gst_quick/decide_rows.vr)
builds existential and universal decisions by induction from pointwise
decisions. [guard_decision](../../crates/verum_source_proof/tests/gst_quick/guard_decision.vr)
uses these for existence and agreement, with separate checks for observation
and field-only status. The root derives the pointwise compatibility decision
from projection equality and the observation bit. The two Boolean equations
for `join`, bit elimination and the distinct tags justify splitting and
rebuilding the conjunction.

## Filtering arbitrary lists of natural keys

[check_exact_fold](../../crates/verum_source_proof/tests/gst_instance/fold.rs)
specializes the proof of `check_exact` from the module graph. Each candidate
is its own natural key. For any predicate `P` on keys, a decision at `p`
carries either evidence of `P(p)` or a refutation `P(p) → Void`. A native
right fold retains the head in the first case and skips it in the second.
Elimination of the same decision proves both recursive equations. The
empty case follows by reduction.

The application supplies 43 of the 47 arguments. It leaves the two lists
and their proofs of strict order from lower bound zero universally
quantified. For every such input, equality of the folded list to the
submitted IDs is equivalent to both clauses of `Exact` with the identity
key. Changing `P(p)` to `P(S p)` in the first clause alone invalidates
the proof. The independent type includes the second clause ruling out
invented IDs.

A separate reduction test filters by `p ≤ 1`. It checks empty input,
all skipped, all retained and `[2,1,0,1,3,2] → [1,0,1]`. The last input
exercises order and multiplicity in the fold alone. It does not meet the
order premises of the equivalence.

## Projected decisions for arbitrary key tables

[quick_iff_event](../../crates/verum_source_proof/tests/gst_instance/event.rs)
applies the imported `quick_iff` term at a table of type
`Nat → List Nat`, a list of positions, an optional observation, an optional
decision and a field-only bit. Each optional list has a presence bit and
a payload. Absence makes the payload irrelevant. Candidate keys and
retained IDs are arbitrary lists with evidence of strict order from zero.
The table is read on candidate keys, so a retained ID outside that list
still violates the origin clause.

For a key `p`, compatibility means that presence of the observation
implies equality between the two projections at the supplied positions.
An absent observation makes every candidate compatible. A present one
uses a list equality decision on the projections. A missing coordinate
projects to zero and an atom `x` to its successor. The fold consumes
these decisions directly. The proof supplies the filter equations and
returns both the retained-list decision and the decision about permission
and policy. Their conjunction is equivalent to the three conditions below.

* Every candidate is retained iff compatible, and every retained key has
  a candidate.
* An active decision requires an observation, a compatible candidate and
  agreement of **all full compatible outputs** with the decision.
* Field-only input forbids an active decision.

The independent type spells out both projections in the first clause.
Prepending position zero to the observation side alone changes that type
and invalidates the same term.

The [closed applications](../../crates/verum_source_proof/tests/gst_instance/cases.rs)
specialize this program to the [numeric inputs](../../crates/verum_source_proof/tests/gst_instance/events.json)
of the five GST cases. They reduce both returned decisions. Each proof
checks against an independently constructed validity type. Adding an
owner with no candidate to the retained list in the claim is rejected.
In `shared-output`, changing only candidate 1's hidden coordinate to
the observation's hidden atom preserves compatibility but breaks full
agreement. A sixth term proves invalidity of the changed event. Giving
it the type that denies the unchanged event fails.

The [transfer check](../../scripts/gst/check_transfers.py) independently
rebuilds the seven native input literals, both key lists and the order
witness from the pinned numeric file. It compares them to the arguments
in each exported proof. It also compares the filtering definitions and
the first 67 arguments with those of `quick_iff_event`. The digest of
the numeric file must be
`53f7cf7ad2ebc1bee0102e4ce3b541ae6543df7ba32e85195485b03fd8a929c9`.
The fixture comparison below checks how the actual reducer derives these
inputs from the external JSON.

## From records to an ordered key list and an output table

The [native record proof](../../crates/verum_source_proof/tests/gst_instance/records.rs)
uses a list with constructors `nil` and `cons(key, output, tail)`. A key
is a natural number and an output is a list of natural numbers. The
list can have gaps between keys, equal outputs, or empty outputs.
Two folds extract the keys in order and build a table. A lookup returns
the first matching output and defaults to the empty list on a miss.
The default alone cannot establish that a candidate exists.

`record_folds` proves the following equality for any decidable equality
on natural numbers, result type, initial value `z` and step function `f`.
The only premise on the records `rs` is that `ordered_bit lo (keys rs)`
returns true, for an arbitrary lower bound `lo`.

```text
foldr (fun k acc => f k (table rs k) acc) z (keys rs) =
foldr (fun (k, y) acc => f k y acc) z rs
```

The induction allows a suffix to use an arbitrary table that agrees
with the suffix's table on keys at least its lower bound. At the head,
the bound permits consulting that table and reflexivity selects the
head output. A tail query is at least the successor of the head key.
Equality with the head would contradict the strict order. The tail can
therefore keep the original table. At the root the agreement proof is
reflexivity for the computed table.

The [applications](../../crates/verum_source_proof/tests/gst_instance/records/applications.rs)
instantiate the same proof at the constructor and the projected filter.
`record_roundtrip` also proves by induction that folding the constructors
rebuilds the original list. `record_filter` equates `wanted` from the
keyed check with direct filtering of the records at arbitrary positions
and an optional observation. Both preserve order. `record_duplicate`
exhibits the failure outside the order hypothesis. On
`[(1, []), (1, [0])]` reconstruction repeats the first output. A checked
observer of the second output distinguishes this result from the input.

[record_membership](../../crates/verum_source_proof/tests/gst_instance/records/membership.rs)
uses the reconstruction equality to prove both directions of

```text
(k, y) ∈ rs  ↔  k ∈ keys rs  ∧  y = table rs k
```

On the left the recursive membership predicate compares the two
original fields separately. On the right key membership rules out a
spurious record even when `y` is empty. For arbitrary predicates `P`
and `Q` on a key and its full output,
[record_policy](../../crates/verum_source_proof/tests/gst_instance/records/policy.rs)
transports the conjunction of two claims in both directions. Some
member satisfies `P`, and every member satisfying `P` also satisfies
`Q`. The second direction transports evidence of `P` to the table
value and evidence of `Q` back to the original payload. Choosing
compatibility for `P` and full agreement for `Q` gives the two
candidate-dependent clauses of permission.

[record_exact](../../crates/verum_source_proof/tests/gst_instance/records/exact.rs)
uses that same membership proof for both clauses of `Exact`. The retained
list can be arbitrary. For every member `(k, y)`, an explicit witness
`∃ i ∈ retained, i = k` must be equivalent to compatibility at `(k, y)`.
For every submitted `i`, the proof must also produce a candidate record
`(k, y)` with `k = i`. Moving to the key list drops only `y` and keeps
the witnessing key and equality. Moving back recovers the precise record
at that key. Changing just the required equality to `k = S i` in the
key-list origin clause invalidates the proof.

Each transfer also checks the unchanged proof at an altered type.
Changes include a prepended key, a discarded payload table, a different
projection, denial of the actual duplicate result, and a successor
lookup in just the membership or universal clause.

## A single law on ordered records

[The record proof](../../scripts/gst/record_law.py) applies four closed
terms to common inputs. Its public variables are a list of candidate rows
`rs`, positions, a presence bit, the observation, an active bit, the
chosen output, a field-only bit, and submitted IDs. Its order premise
checks both the row keys and the submitted IDs. The table, folding
equations and decision procedures are constructed inside the term.

Write `P(k,y)` for agreement with the observation at the requested
positions whenever the observation is present. Define three predicates.

* `A` says that folding the filter over the rows returns the submitted IDs.
* `E` is the two-sided record exactness condition above, using `P`.
* `S` requires presence, a matching row and agreement of **every**
  matching row with the **whole** chosen output when active. Field-only
  mode requires inactivity.

For a proposition `X`, `D X` carries a witness of `X` or a refutation
`X → Void`. The two closed results after the inputs and premise are

```text
record_law   Σ d₀ : D A. Σ g₀ : D S.
               Π d : D A. Π g : D S. Holds(join(read d, read g)) ↔ (E × S)
record_read  Σ d₀ : D A. Σ g₀ : D S. Holds(join(read d₀, read g₀)) ↔ (E × S)
```

`record_filter` transports the equality decision along the path between
the keyed and direct filters. `record_exact` transports both exactness
clauses. `record_policy` transports existence and unanimity under the
active branch. The decision transport preserves the tag of a witness or
refutation, so the proof from `quick_iff_event` applies in both directions.
The second term instantiates that law with its own two decisions through
a dependent function, keeping the elimination independent of the size of
the event proof.

[The replay gate](../../scripts/gst/check_record_law.py) checks the four
Rust exports and both unshared target types against reviewed digests.
[Closed subterm sharing](../../scripts/gst/record_sharing.py) introduces
ordinary native `Let` binders. Independent expansion must reconstruct every
input byte for byte before verification. Both workers check the entire
term. On the reviewed inputs the requests occupy 699,488 and 760,045
bytes under the standard 1 MiB, 65,536-node and depth-128 limits.

Five controls keep the proof fixed. They replace output equality with
projected equality, use the presence bit for field-only mode, filter by
the chosen output, remove the order check on submitted IDs, or drop the
second decision from the final read. A type mismatch shows that the
same proof cannot certify that change. It does not refute an arbitrary
alternative proposition.

## Four closed applications to one projected event

The [concrete test](../../crates/verum_source_proof/tests/gst_instance.rs)
uses a candidate's natural ID as its representation. The ID determines
its singleton output. Zero emits `[0]` and every successor emits `[1]`.
Fix projection `[0]`, a present observation `[1]`, lower bound zero and
candidates `[0,1,2]`. In this representation a singleton view is its
atom, so compatibility is the identity type between the emitted atom
and 1. Candidates 1 and 2 agree on their output and retain distinct IDs.

The test [reviews the 16 modules](../../crates/verum_source_proof/tests/gst_support/quick_graph.rs)
of the list proof. Its first two applications use the nine-module subgraph
ending in `check_exact` and supply all 47 arguments. These include
[Peano order and membership](../../crates/verum_source_proof/tests/gst_support/nat.rs),
[list induction](../../crates/verum_source_proof/tests/gst_support/list_terms.rs)
and [the filter and its laws](../../crates/verum_source_proof/tests/gst_instance/filter.rs).
The recursive filter discards zero and preserves each successor's ID.
Induction on the key supplies the compatibility decision and both branch
equations for arbitrary tails. The kernel checks the order witnesses on
the two concrete lists.

| Submitted IDs | Closed result | Use of `check_exact` |
| --- | --- | --- |
| `[1,2]` | `Exact` | The filter reduces to the submitted list. Reflexivity and the forward implication give both clauses. |
| `[1,3]` | `Exact → Void` | The reverse implication would identify `[1,2]` with `[1,3]`. Transport the proof that every entry is at most 2. The second bound becomes `3 ≤ 2`, which reduces to `Void`. |

Both submitted lists are strictly increasing. The second omits ID 2 and
invents ID 3. The two judgments have no unfilled premises. Exchanging
their ID lists in the claimed types must fail. Further controls attempt
reflexivity for the wrong IDs and order evidence for `[1,1]`.

The [other two applications](../../crates/verum_source_proof/tests/gst_instance/quick.rs)
supply all 70 arguments of `quick_iff`. Keep the IDs `[1,2]` and confirm
the output `[1]`. Only the field-only bit changes. Native induction
implements [Boolean ordering](../../crates/verum_source_proof/tests/gst_instance/order.rs)
and [equality decisions for naturals and lists](../../crates/verum_source_proof/tests/gst_instance/equality.rs).
Each [decision](../../crates/verum_source_proof/tests/gst_instance/decision.rs)
carries a proof or refutation. The kernel checks canonicality by reducing
both order tests. Since the observation is present, applying compatibility
to the presence proof recovers the filter's atom equality.

| Field-only | Closed result | Use of `quick_iff` |
| --- | --- | --- |
| Off | `Valid` | The joined bit reduces to true. Reflexivity and the forward implication establish exactness, permission and the field policy. |
| On | `Valid → Void` | A validity proof would force the joined bit to be true by the reverse implication. It reduces to false because a full decision is present. |

Both terms use the two witnesses returned by the applied root as the
arguments of its universal law. The tests replace the field-only bit in
the claimed types while keeping these terms fixed. Neither term may check
at the other policy. These applications encode a present singleton output
and its view by one atom. They do not prove the general coordinate map,
the option encoding, or a connection to the JSON decoder.

## A shared view with different full outputs

The [list projection](../../crates/verum_source_proof/tests/gst_instance/projection.rs)
uses two inductions. The output list determines a lookup function on
natural positions. The list of positions determines the ordered list of
lookup results. Zero encodes a missing coordinate and `S n` encodes a
present atom `n`. For instance, positions `[2,0,1,0]` on output `[0,7]`
produce codes `[0,1,8,1]`. The controls reject replacing the missing
coordinate with a present zero or permuting the answers.

Take just IDs 1 and 2, retain both, observe `[1]` at position 0, switch
field-only mode off and propose the full output `[1,1]`. In both cases
each candidate projects to `[some 1]`, encoded as `[2]`.

| ID 1 output | ID 2 output | Closed judgment |
| --- | --- | --- |
| `[1,1]` | `[1,2]` | `Valid → Void` |
| `[1,1]` | `[1,1]` | `Valid` |

The two applications of `quick_iff` use recursive list equality on views
and, separately, on complete outputs. Transport along equality of views
recovers equality of the first atoms at these positions. Transport in the
other direction lifts an atom equality to the singleton view. These two
maps justify using the same filter equations. The kernel checks each row
and its view against explicit literals.

The exported pair `quick_iff_disagreement` changes the first refutation's
claim to a refutation of the second event. The pair `quick_iff_agreement`
tries to use the proof of the second event for the first. Both
substitutions must fail.

## Sharing the decision procedure across three comparisons

Add candidate 0 and keep the submitted IDs `[1,2]`. Candidate 0 emits
`[0,0]` when the second coordinate is the ID and `[0,1]` when it is always
1. Neither output fits the observation. The filter has to exclude 0 in
both applications. Agreement still depends on the full outputs of 1 and 2.

In the [three-candidate test](../../crates/verum_source_proof/tests/gst_instance/quick.rs)
one outer `let` binds the closed decision procedure for equality of lists
of naturals. Inside the lambda taking the reviewed `quick_iff` proof, the
proof is variable 0 and the comparator is variable 1. The same variable
supplies arguments 51, 53 and 55 (counting from zero), for IDs, complete
outputs and encoded views. Each comparison gets its own operands and
produces its own evidence. The inner `let` still binds the result of the
70-argument application. Both links use ordinary native proof rules.

| Judgment | Three copies, bytes | Outer binding, bytes | Required result |
| --- | ---: | ---: | --- |
| `quick_iff_shared_agreement` | 853874 | 730299 | `Valid` |
| `quick_iff_shared_disagreement` | 885263 | 761688 | `Valid → Void` |

These are compact JSON sizes of the original native judgments including
the statement, certificate and metadata. Sharing saves 123575 bytes in
each case. The test compares sizes at equal statements and metadata, then
replays the shared terms and their changed claims under the standard limits.

In a separate experiment the expanded agreement case exhausted the
substitution checker's normalization budget. The expanded disagreement
case succeeded. Binding the comparator *inside* the proof lambda saved
the same bytes but still exhausted normalization on agreement. Moving
the binding outside lets beta reduction substitute small references for
repeated parameters. The [head reducer](../../crates/verum_proof/src/proof_checker/head.rs)
charges for extra copies at substitution. Serialized size alone does
not predict this cost. These examples leave open arbitrary list lengths,
positions and output families.

## When padded columns determine a complete output

For an active decision [the planner](../../scripts/gst/reduction/src/lib.rs)
uses a common width covering every candidate output and the proposed
decision. At a missing coordinate it records a gap. For example, at width
two the outputs `[7]` and `[7,0]` give `[7,gap]` and `[7,present(0)]`.
They agree on the first column but cannot support the same full decision.

[padded_iff](../../crates/verum_source_proof/tests/gst_padded/padded_iff.vr)
proves the following equivalence for arbitrary lists of atoms.

```text
length(xs) ≤ width ∧ length(ys) ≤ width
  → ((∀ i < width, coordinate(i,xs) = coordinate(i,ys)) ↔ xs = ys).
```

The proof first compares the two lists at every index in the left list
and separately at every index in the right list. An empty list facing a
nonempty one gives a gap against a present atom at zero. For two nonempty
lists, injectivity of the presence constructor identifies the heads.
The successor equation for lookup gives both comparisons on the tails.
List induction now yields equality. The common bound implies both directed
comparisons by transitivity. Equality implies agreement by substitution.

The [test](../../crates/verum_source_proof/tests/gst_padded.rs) checks the
full type and applies the proof to native lists. The local laws of length,
order, presence and lookup stay explicit. The transfer to Lean removes
the last column by changing `i + 1 ≤ width` to `i + 2 ≤ width`. Separate
controls remove each bound, change the missing or present coordinate
rules, skip a tail cell or compare different indices.

### From column tags to output equality

The [encoder](../../scripts/gst/reduction/src/encode.rs) builds each
column's dictionary from that column's values, its target, a gap and a
present zero. A tag number can therefore denote different atoms in two
columns. [columns_iff](../../crates/verum_source_proof/tests/gst_columns/columns_iff.vr)
uses a family of types `cell(i)` indexed by position. It requires
`decode(i,encode(i,a)) = a` only when `known(i,a)` holds. Applying
`decode(i,·)` to an equality of tags recovers equality of the two
represented values. Conversely, equal values produce equal tags.

For an active decision and a present candidate, the inputs must bound both
output lengths, establish dictionary membership at each compared position,
and identify the row and target tags with their encoded coordinates.
The proof transports every column comparison through this local law and
applies `padded_iff` to obtain agreement on complete outputs in both
directions. A gap in every column can also come from an absent candidate.
This is why the presence premise matters even at width zero.

The [two-module test](../../crates/verum_source_proof/tests/gst_columns.rs)
checks the import, both full types and both native proofs. The changed
claim sent to Lean uses membership in the next dictionary to justify decoding
in the current one. Other controls replace either represented value or tag,
remove the candidate or decision guard, or skip the last comparison.

## Why a single required slot suffices

The [reducer](../../scripts/gst/reduction/README.md) merges the two ID
lists. A retained ID with no candidate gets its own slot. For the entire
merged domain let `K(i)` mean retained, `S(i)` mean present and compatible,
and `F(i)` mean full output agreement. The domain has an anchor `a` satisfying

```text
(∃ i, K(i)) → K(a).
```

[Event::plan](../../scripts/gst/reduction/src/lib.rs) selects the first
retained slot if there is one. Otherwise it takes slot zero. If both
lists are empty, a sentinel with no owner keeps the domain inhabited.
In the empty-retention case the displayed implication holds vacuously.
It never establishes that an owner survives.

The [first retained key proof](../../crates/verum_source_proof/tests/gst_first_retained/first_retained.vr)
derives the selection condition for a strictly ordered retained list.
Each member must occur in at least one slot. A slot must denote at most
one key. Several slots may denote the same key. The proof selects one
slot before quantifying over survival predicates. If the list is empty,
the slot is the supplied fallback. Otherwise, among retained keys the
selected slot represents exactly the key with no smaller retained member.
The theorem uses the abstract order and list laws of the source proof.

[scan_anchor](../../crates/verum_source_proof/tests/gst_scan_anchor/scan_anchor.vr)
identifies this witness with the result of a scan over ordered slots.
The empty scan returns the fallback. A retained head ends the scan.
A head without a retained key is skipped. The proof needs strict ordering
of represented keys and coverage of every retained slot, including when
the first slot is skipped. This additional ordering premise excludes
duplicate retained slots for a key.

[scan_survival](../../crates/verum_source_proof/tests/gst_scan_survival/scan_survival.vr)
imports both proofs through the module graph. If retention agrees with
survival at every slot, a survivor exists exactly when the slot returned
by the scan survives. In particular the empty input does not yield a
survivor just because a fallback exists.

[scan_fold](../../crates/verum_source_proof/tests/gst_scan_survival/scan_fold.vr)
derives the three scan equations from a left fold over global positions.
On a miss the accumulator is unchanged. On a hit insertion fills an
empty accumulator and preserves a previous selection. By induction the
fold over any suffix preserves an occupied accumulator. The fallback
is applied only after the complete fold. Renumbering positions when
taking a suffix would change the statement.

The eight-module graph rooted at
[fold_survival](../../crates/verum_source_proof/tests/gst_scan_survival/fold_survival.vr)
uses those equations to derive the anchor condition and the existential
test directly from the fold. No selected position or global scan law
is supplied. Connecting the concrete two-cursor merge to the ordered
positions, including coverage and conversion to local segment indices,
remains a separate obligation.

Under `∀ i, K(i) ↔ S(i)`, [anchor_iff](../../crates/verum_source_proof/tests/gst_anchor/anchor_iff.vr)
proves `(∃ i, S(i)) ↔ S(a)`. Transfer any witness to `K`, apply the
selection condition and transfer back at the anchor. Conversely, the
anchor itself supplies a witness. Without the selection condition,
two slots with only the second retained and surviving would refute the
forward implication at the first slot.

The [encoder](../../scripts/gst/reduction/src/encode.rs) marks just the
anchor as required, using its local index in the segment that contains it.
The proposition corresponding to all slot checks is

```text
∀ i, (K(i) ↔ S(i)) ∧
     (active = yes → seen = yes ∧ field_only = no ∧
       (i = a → S(i)) ∧ (S(i) → F(i))).
```

The statement of `segmented_iff` equates this to the conjunction of

- `∀ i, K(i) ↔ S(i)`,
- `active = yes → seen = yes ∧ (∃ i, S(i)) ∧ (∀ i, S(i) → F(i))`,
- `field_only = yes → active = no`.

The forward implication reads the required test at the anchor and keeps
full agreement quantified over all owners. The reverse implication uses
`anchor_iff` to supply the local witness and transports it along the slot
equality. Bit elimination justifies exchanging the field and decision
conditions. The domain here spans **all** segments. Choosing a separate
anchor per segment would impose a stronger and generally false condition.

## Relating slots to the two lists

The [merged_iff proof](../../crates/verum_source_proof/tests/gst_merged/source.rs)
uses a relation `slot(o,i)` between a global slot and an ID. Each slot
carries at most one ID. Each candidate key and each retained ID must
have a slot. Equal keys identify candidates in the candidate list. These
premises allow several slots with the same key and an unlabelled sentinel.
The proof takes candidate membership, retained membership, compatibility
and full agreement as independent predicates. It defines

```text
K(o) := ∃ i, slot(o,i) ∧ i ∈ ids
S(o) := ∃ p ∈ ps, slot(o,key(p)) ∧ compatible(p)
F(o) := ∃ p ∈ ps, slot(o,key(p)) ∧ agrees(p).
```

Three equivalences follow under the same premises.

| Slot formulation | Candidate formulation |
| --- | --- |
| `∀ o, K(o) ↔ S(o)` | Both clauses of `Exact` |
| `∃ o, S(o)` | `∃ p ∈ ps, compatible(p)` |
| `∀ o, S(o) → F(o)` | `∀ p ∈ ps, compatible(p) → agrees(p)` |

For the first equivalence the proof imports `exact_membership` and
transports the slot witnesses to the corresponding keys. Coverage of
retained IDs makes an invented key observable even when no candidate
has that key. Candidate coverage suffices to carry a survivor into a
slot. For the last equivalence, witnesses to `S(o)` and `F(o)` can be
different terms. The single-ID premise identifies their keys and
candidate uniqueness transports agreement back to the requested row.
The sentinel has no witness to any of the three predicates.

## From global rows to local judgments

Let `P(o)` be the entire slot proposition in `segmented_iff`, including
the test against the **global** anchor. For segment type `J`, local slot
types `Kj(j)` and map `owner(j,k)`, `partition_iff` proves

```text
(∀ o, ∃ j : J, ∃ k : Kj(j), owner(j,k) = o)
  → ((∀ o, P(o)) ↔ (∀ j, ∀ k : Kj(j), P(owner(j,k)))).
```

The forward direction specializes at the mapped slot. The reverse direction
transports a local proof along the supplied equality. This works for
overlapping blocks. It gives no count, disjointness or guarantee that a
host-generated collection of intervals covers a particular input.
The [partition test](../../crates/verum_source_proof/tests/gst_partition.rs)
also supplies a concrete coverage term for blocks of widths two and one.
Repeating a witness, changing blocks and shifting an in-range local index
are separate negative controls.

[covered_iff](../../crates/verum_source_proof/tests/gst_merged.rs)
applies `partition_iff`, `segmented_iff` and `merged_iff` to the same
predicates. Under their coverage, uniqueness, bit and anchor premises
it gives both a global equivalence and a pointwise refutation rule.

```text
(∀ j, ∀ k : Kj(j), P(owner(j,k))) ↔ Valid
∀ j, ∀ k : Kj(j), (P(owner(j,k)) → Void) → Valid → Void
```

Here `Valid` has the candidate clauses and bit implications above, with
`compatible` and `agrees` still supplied by the caller. The second rule
applies the reverse implication at exactly the refuted index. Absence of
a survivor there fails to establish a refutation. A filtered-out candidate
can occur in a valid event. The proof requires neither a decision procedure
for arbitrary predicates nor the ability to extract a counterexample
from every failure of a universal proof.

In the [finite reduction](../../scripts/gst/reduction/src/lib.rs), the
intended global slot is `bounds[j].slots.start + k`, with
`0 ≤ k < bounds[j].slots.len()`. A slot number need not equal its numeric
ID. It is the index in the merged union. The producer needs to preserve
the segment-specific owner type and show that its finite predicate at
`k` expresses `P` at that global slot. A checked false instance at one
local slot refutes the universal claim by specialization. Failure to
type-check a proposed universal proof supplies no such instance.

## When a false bit rules out validity

[false_row](../../crates/verum_source_proof/tests/gst_merged/false_row.vr)
uses a bit type with exhaustive cases, distinct values and a selector
`sel(b,x,y)` satisfying the two branch equations. The following notation
expands to the selector tree in the
[reconstructed segment goal](../../scripts/gst/reduction/src/judgment.rs)
after substituting the local bindings.

```text
neg(x)      = sel(x,no,yes)
and(x,y)    = sel(x,y,no)
imp(x,y)    = sel(neg(x),yes,y)
live        = and(present,imp(seen,matched))
exact       = sel(kept,live,neg(live))
permission  = and(and(and(seen,neg(field_only)),imp(required,live)),imp(live,full))
result      = and(exact,imp(active,permission))
post        = sel(yes,and(yes,result),yes)
```

For a fixed `o = owner(j,k)`, the caller supplies four links.

| Bits at this position | Required evidence |
| --- | --- |
| Retention | `kept = yes ↔ K(o)` |
| Presence and projection | `live = yes ↔ S(o)` |
| Anchor marker | `required = yes → o = a` |
| Complete output comparison | `active = yes → S(o) → F(o) → full = yes` |

The last two links are one-way. A comparison over an empty set of
columns may succeed even in a slot without a candidate. The proof needs
its result only for a survivor under an active decision. When `seen = no`,
the implication inside `live` succeeds independently of the match bit.

Given the links, `false_row` shows that a proof of the row proposition
would force the very same postcondition to be true, contradicting
`post = no`. The [failed_event proof](../../crates/verum_source_proof/tests/gst_merged/failed_event.vr)
instantiates that result with the displayed definition of `live` and
applies `covered_iff` at the same `j,k`. Under its global premises and
the local links, it establishes `post = no → Valid → Void`.

## When all postconditions hold

[true_row](../../crates/verum_source_proof/tests/gst_merged/true_row.vr)
recovers the row proposition from `post = yes`. It eliminates the two
postcondition guards, obtains both implications of exactness from the
bit comparison, then opens the permission branch only when a decision
is present. The anchor and full comparison links run in the opposite
direction to the ones in `false_row`.

The [post_iff proof](../../crates/verum_source_proof/tests/gst_merged/source.rs)
takes five tables `kept`, `present`, `matched`, `required` and `full`, each
indexed by a segment `j` and an element `k : Kj(j)`. It expands the selector
tree above with the corresponding entries. In addition to the global
premises of `covered_iff`, assume these links for every pair `j,k`, writing
`o = owner(j,k)` and omitting the table indices.

```text
kept = yes ↔ K(o)
live = yes ↔ S(o)
active = yes → (required = yes ↔ o = a)
active = yes → S(o) → (full = yes ↔ F(o))
```

The resulting statement is

```text
(∀ j, ∀ k : Kj(j), post(j,k) = yes) ↔ Valid.
```

The forward direction uses `true_row` at every position and applies
`covered_iff`. One positive witness per segment would miss errors at
other positions. Even with no decision, the retention and survival
bits must agree everywhere. For two empty lists, the sentinel can
satisfy exactness. Under an active decision, the sentinel is the
anchor and would have to survive, which it cannot do.

In the reverse direction, a false bit at any chosen position would
contradict `Valid` by `failed_event`. When the decision is absent,
the proof first shows that replacing the entire guarded expression
preserves falsity. It can therefore use a marker set to `no` without
assuming anything about the actual inactive marker. Exhaustiveness of
the bits then yields `post(j,k) = yes` at that same position.

## From a finite certificate to a logical row

[`Plan::replay_rows`](../../scripts/gst/reduction/src/rows.rs) reconstructs
each segment's expected type from the event and checks the original
finite proof at that type. It then instantiates the row rules with those
table reads. [`live_iff`](../../scripts/gst/reduction/src/rows/live_iff.vr)
links the computed survival bit to presence and conditional comparison.
A successful segment yields `∀ k : Owner, Row(k)`. A verified false
instance yields `Row(k) → Void` at the same local index. The latter
requires a positive proof of the false bit. A failed check or a size
limit cannot supply it.

The [row replay](../../scripts/gst/reduction/tests/rows.rs) checks six
universal proofs and three local refutations across three events. The
failure at local position 21 in the second block has global position
117. Position 64 in the last block of the extra-ID event has global
position 256. Substituting the preceding position or changing the
comparison must fail. The field projection remains present even when
the decision is absent.

The propositions concern the reconstructed tables. The correspondence
between those tables and the input lists, and the identification of
the generated check with Lean's `quick e`, remain open.

## One term over all segment carriers

[`Plan::compose`](../../scripts/gst/reduction/src/compose.rs) replays a
manifest against the plan and builds a distinct native judgment. Let
`U` be the disjoint sum with one constructor `Cj : Owner_j → U` for
each segment. The nominal name of `U` includes the manifest digest.
The dispatch function `F` has defining branches
`F(Cj(k)) = predicate_j(k)`, where each predicate is the unreduced
contract in the corresponding segment statement.

| Result of replay | Additional native claim | Evidence |
| --- | --- | --- |
| All segments valid | `∀ u : U, F(u) = true` | Eliminate the sum and use the checked universal proofs as cases. |
| A segment refuted | `F(Cj(k)) = false` | Use the checked false instance for the first reported pair `(j,k)`. |

Both statements include all predicate branches. In the negative case
the proof needs only one local witness, even though the replay checks
every segment. A successful call can therefore return an invalid event
with an accepted certificate of falsity. Inspect `checked().verdict()`,
`judgment()` and `native()` together. The joint term has its own admission
budget and can exceed it even if every individual segment fits.

The larger encoding shares the closed owner enumeration inside each
predicate and repeated constructor values inside a lookup table. If a
table binds `k` values, its open owner index increases by `k`. The
motive refers to the owner type above the predicate lambda. Arm order
and multiplicities stay fixed. For 1,024 deciding owners in sixteen
segments, the independent reconstruction expands all 80 tables and
compares all 5,120 arms to the checked local predicates. Lean accepts
the compact global term and rejects its opposite endpoint. The
982,190-byte typed judgment has SHA-256
`e098cf7ea2aff7c773c22790d2cd6bcad9904d4c189f948eb0ffe9587f9694b4`.
This digest is for the test's interned event with atom 9. A JSON case
binds its original byte string and has a different nominal sum type.

The [mixed cases](../../scripts/gst/reduction/tests/support/mixed.rs)
alternate the output and omit just the last surviving owner. For
768 and 1,024 owners, replay checks the original tables and the
refutations at global indices 767 and 1,023. The preceding slot and
the same slot one block earlier satisfy the predicate. Both kernels
reject those substitutions and the opposite endpoint with the same
proof term. This checks indexing across the block boundary as well
as within the final block.

The sum provides exactly one tag per submitted block. Its induction
principle gives coverage of **that sum** directly. Identifying the sum
with the complete merged ID domain is a separate step. The assembled
term does not specialize `partition_iff`, `segmented_iff` or `quick_iff`
at a GST event. The Rust interface binds the event and segment metadata.

## Reproduce and check the boundaries

From the Verum root on Unix, export `CARGO_TARGET_DIR` as an absolute
private build directory. Use an executable temporary filesystem for the
worker copies. The commands below share a shell and a reviewed checkout.

```sh
test -n "$CARGO_TARGET_DIR" || exit 2
cargo build --locked -p verum_source_proof --bin verum-source-replay
cargo build --locked -p verum_proof --features process --bin verum-proof
export VERUM_NATIVE_WORKER="$CARGO_TARGET_DIR/debug/verum-proof"
cargo test --locked -p verum_source_proof --test gst_quick --test gst_anchor \
  --test gst_partition --test gst_instance --test gst_bounds --test gst_merged \
  --test gst_first_retained --test gst_scan_anchor --test gst_scan_survival \
  --test gst_padded --test gst_columns \
  -- --test-threads=1
```

The [quick test](../../crates/verum_source_proof/tests/gst_quick.rs) checks
16 modules. The anchor and segmented proofs form a separate two-module
graph. These tests compare the imported declarations, edges and entire Pi types
against [independent list statements](../../crates/verum_source_proof/tests/gst_quick/statement.rs),
[dependency statements](../../crates/verum_source_proof/tests/gst_quick/dependencies.rs)
and [owner statements](../../crates/verum_source_proof/tests/gst_support/owner.rs).
They require a bound module receipt and native acceptance of each node.
The partition test checks a standalone source theorem and a native
application to the two concrete blocks.
The ten-module merge test independently constructs the
[six statements](../../crates/verum_source_proof/tests/gst_merged/statement.rs)
for `merged_iff`, `covered_iff`, `false_row`, `failed_event`, `true_row`
and `post_iff` and checks the four other dependencies. It shifts an
index within the same segment in each direction and changes the anchor,
observation and full comparison separately. One native substitution
replaces the universal local quantifier with an existential one.
Source mutations change witness scope, order, presence, nonemptiness,
unanimity, the second decision, and the anchor premise. Separate native
controls keep the proof term fixed while replacing both copies of its type.

Build the [Lean reference checker](../../verification/external/lean/README.md)
with its pinned toolchain and replay the general proofs and closed applications.

```sh
(cd verification/external/lean && LEAN_NUM_THREADS=1 lake build verum_replay_checker)
export VERUM_LEAN_REPLAY="$PWD/verification/external/lean/.lake/build/bin/verum_replay_checker"
python3 -B scripts/gst/check_transfers.py "$CARGO_TARGET_DIR" "$VERUM_LEAN_REPLAY"
python3 -B scripts/gst/check_record_law.py "$CARGO_TARGET_DIR" "$VERUM_LEAN_REPLAY"
```

The first gate checks 55 pairs. The second reconstructs the two record
judgments from a fresh `gst_instance` export. Both gates require acceptance
of the originals and `TypeMismatch` on all changed claims. Process failure,
resource exhaustion or unsupported syntax leave the goal open. This checks the exported terms. Equivalence to
Lean's source definitions remains a separate translation obligation.

### Concrete finite judgments

For local reproduction, record the SHA-256 digests of the two workers
just built. A deployment needs independently trusted release digests.

```sh
export VERUM_SOURCE_REPLAY="$CARGO_TARGET_DIR/debug/verum-source-replay"
export VERUM_SOURCE_SHA256="$(shasum -a 256 "$VERUM_SOURCE_REPLAY" | cut -d ' ' -f1)"
export VERUM_NATIVE_SHA256="$(shasum -a 256 "$VERUM_NATIVE_WORKER" | cut -d ' ' -f1)"
manifest=scripts/gst/reduction/Cargo.toml
cargo build --locked --manifest-path "$manifest" --example partial_event
python3 -B scripts/gst/check_events.py "$GST_ROOT/examples/partial-event/fixture.json" \
  "$CARGO_TARGET_DIR/debug/examples/partial_event"
cargo test --locked --manifest-path "$manifest" --test gst_reduction -- --test-threads=1
cargo test --locked --manifest-path "$manifest" --test lean_segments \
  -- --ignored --test-threads=1 --nocapture
cargo test --locked --manifest-path "$manifest" --test rows \
  -- --include-ignored --test-threads=1
```

The [fixture comparison](../../scripts/gst/check_events.py) pins the GST
file by SHA-256 and submits each case separately through `review` and
`replay`. The reducer must reproduce the numeric event digest, including
the ordering of retained IDs and label assignment, on all five inputs
and six changes. Each change requires a false instance at the expected
merged slot with the same worker digests. This is a cross-check of the
encoder on these inputs. It supplies no general proof of the Rust merge.

The [segment replay](../../scripts/gst/reduction/tests/lean_segments.rs)
uses `Case::plan` and `Plan::evidence` on the three pinned inputs in the
[reduction guide](../../scripts/gst/reduction/README.md). Each has 256
candidates with the same output, an observation, a field-only projection
and no decision. The retained names start in reverse order. The frontend
interns the IDs and enumerates retained IDs in increasing numeric order
before the canonical check.

| Retained names | Half-open slot ranges | Universal proofs | Concrete false instances |
| --- | --- | --- | --- |
| All 256 | [0,96), [96,192), [192,256) | 3 | None |
| Omit 117 | [0,96), [96,192), [192,256) | 2 | Segment 1, local 21 |
| Omit 117 and add an unknown name | [0,96), [96,192), [192,257) | 1 | Segment 1, local 21 and segment 2, local 64 |

Segment and local indices start at zero. Here the two offending IDs are
117 and 256. Each row binds the exact JSON and interned event. Each segment
binds the three index intervals, generated source, full statement and
judgment. The [target reconstruction](../../scripts/gst/reduction/src/judgment.rs)
checks the finite predicate independently of source elaboration. The
[reference path](../../scripts/gst/reduction/src/reference.rs) sorts the
union of IDs, uses ranks in both inputs to check the three ranges and
rebuilds the columns from the event. It uses source hashes and declaration
offsets to identify nominal types. These checks still depend on the
interned input and on Rust code outside the proof kernel.
The [worker adapter](../../scripts/gst/reduction/src/workers.rs)
requires native acceptance of the selected judgment in both cases.
For a refuted segment it selects the separate proof of `valid(k) = false`.
Lean receives that proof or the universal proof, then the same term with
only the final Boolean endpoint reversed.

The same test then runs `Plan::compose` for each event. It compares all
dispatch branches and the selected proof terms with their local
fingerprints. It reconstructs the whole conclusion from the reviewed
positions. Each sum has an opposite-endpoint control. For both refuted
events two further controls move the witness from ID 117 to ID 118
(same block, next local index) and ID 21 (previous block, same index).
These positions are retained correctly. Across the local and combined
judgments the expected Lean verdicts are 12 acceptances and 16
`TypeMismatch` rejections.

In the last event both 117 and 256 fail. The two claims of falsity
can reduce to the same equality. The test checks syntactic identity of
the requested position separately. A type checker accepting a true
refutation does not establish that the position was the first reported
one. The [other reducer tests](../../scripts/gst/reduction/tests/gst_reduction.rs)
cover decisions, missing observations, sparse IDs and manifest tampering.

For the verifier digests recorded in the reduction guide, the
[`compose` command](../../scripts/gst/reduction/examples/partial_event.rs)
produced the following closed native judgments. The hash covers the exact
stdout bytes without a trailing newline. A different verifier pair
changes the manifest digest and hence the nominal sum type.

| Input | Bytes | SHA-256 of the judgment |
| --- | ---: | --- |
| All | 842025 | `5f494a57bf23dba3b9d131d88cb9b06ef9fb70e919cd8bd8e3cabf95ffd4df45` |
| Omit 117 | 402707 | `13f230bbf2999aa9343e2fde979d4afcac16718aa56c30c634efdb271154e26f` |
| Omit 117 and add an unknown name | 404003 | `15efd0483b98e13ce829c4c542dfe423ebc85a847dd24317aba6e46787e9624e` |

## Remaining specialization work

1. Establish the correspondence between the native two-field list and GST's Lean
   `List Candidate`. Checking a native proof with a checker written in
   Lean does not establish that translation.
2. Prove that the option codes, recursive map and equality decisions
   implement the GST definitions for arbitrary positions and outputs.
   Include absent observations and empty outputs.
3. Discharge the premises of `covered_iff` for the actual union of keys,
   including unknown IDs and the sentinel. Prove preservation of all inputs
   by interning, retained-ID ordering, merging and segment partitioning.
4. Take the checked local rows back to the original input lists and
   discharge the remaining event premises of `failed_event` and `post_iff`.
   Discharge the length bounds, lookup equations, dictionary and tag
   premises of `columns_iff` for the actual encoder. Prove that decoding,
   projection columns, local
   indices, segment boundaries and the final receipt preserve the exact
   event. A checked finite instance alone gives no generic correctness
   theorem for the Rust producer.

The [JSON frontend](../../scripts/gst/reduction/src/case.rs) accepts one
non-service case within the reducer's bounds. A typed `Event` permits a
wider range of inputs, including empty lists and missing coordinates.
Neither route checks forecast provenance, authenticates observations,
or covers the per-coordinate query and answer rules of GST's
`Answer.lean`. Resource limits bound each finite replay separately.
