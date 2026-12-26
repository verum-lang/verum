# Finite checks for GST role profiles

T6301 covers two finite parts of `goal:strata:profiles`. The reference is
`GSTProfiles.fits_spec` in `tests/Profiles.lean` at GST revision
`c55806a38a073e6891494a1657d79ddbe65b0baf681ed721a4ea6f4defcf69bc`.
The Lean file has SHA-256
`e9032934bdd19e2d22c5990d7ebbb6b9ec083b81e12d7641b647ec8bf5263227`.

## Replay

From the Verum root, with a private Cargo target, run the self-contained tests.

```sh
cargo test --locked -j1 -p verum_source_proof --test gst_profiles -- --test-threads=1
```

To compare the fixtures with an available GST checkout, also run

```sh
python3 -B crates/verum_source_proof/tests/gst_profiles/check_gst.py /path/to/gst
```

The comparison reads five files. The exact SHA-256 pins in `check_gst.py`
cover the Lean source, `tools/role_check.py`, and the three ontology inputs
`roles.json`, `role-rules.json` and `contexts.json`. The comparison runs no GST
code. It reconstructs the role requirements and compares each Verum function
body with the corresponding rows. A change to any pinned input requires
review. The Rust tests need neither GST nor Python.

## Two rows over two atoms

In `bounded.vr`, each row A or B requires an arbitrary subset of
`Finite` and `Lower`. The four observation bits say which atoms must
hold and which are forbidden. The two selection bits say which rows
must be satisfied. Empty requirements, conflicting observations and
identical rows are included. If two rows use a shared role key, the
corresponding cases have equal selection bits.

`fits_pair` takes the union of positive observations and the requirements
of selected rows, excludes forbidden atoms and the simultaneous presence
of `Finite` and `Lower`, and tests every unselected row for a missing atom.
Independently, `realizes` tests a candidate valuation directly, including
both directions of the requested role equality. `agrees` compares the
decision with the disjunction over **all four** candidate valuations.

Eight contracts specialize the three bits `want A`, `want B` and
`forbid Finite` in that order. The test checks the complete set of
specializations and 128 assignments per contract, for 1,024 inputs.
Splitting keeps individual judgments inside native admission limits.
The composition of these eight domains is checked by the test driver.

## The recorded GST contexts

`roles.vr` checks the least-extension decision against an explicit mask
law for each distinct input. Roles follow the context's listed order,
with `w0` the first role. The positive base includes both `yes` and
`assume`. Each selected role has a single conjunction of requirements.
The input check rejects alternative routes. Contexts share a function
only when the ordered roles, observations, assumptions and prohibitions
coincide. Each context keeps its own identity in the comparison.

| Representative | Contexts | Roles per context | Admitted masks per context |
| --- | ---: | ---: | ---: |
| `unbound` | 1 | 8 | 96 of 256 |
| `inclusion` | 3 | 2 | 1 of 4 |
| `functions` | 4 | 2 | 1 of 4 |
| `tuples` | 22 | 1 | 1 of 2 |
| `maxconstant`, `maxorder`, `maxcycle`, `maxsilent` | 4 | 1 | 1 of 2 |
| `poweraccess` | 1 | 2 | 1 of 4 |

For `unbound`, L1 and L2 conflict, either implies L5, and Max implies
Cls. The other role bits are free. The kernel checks the stated laws
over **278 distinct inputs** across nine contracts. Counting all 35
contexts and 50 role rows gives 340 context/mask combinations.

The optional Python comparison independently enumerates candidate
valuations. It groups unobserved atoms with the same row membership
because each row tests their conjunction. Either value of that conjunction
can be realized. It keeps `Finite` and `Lower` separate for the conflict
test. The resulting sets match the mask laws in every context, giving
130 admitted and 210 refused combinations with multiplicity.

## Trust boundary

The Rust tests require ordinary `verum-source-finite/1` elaboration,
the declared Boolean domains, no preconditions, a single postcondition
and independent native replay. All ten changed source contracts must
produce `type_mismatch` and a separately accepted counterexample.
Deleting an induction branch from an otherwise unchanged certificate
must also fail.

Source transcription, specialization coverage and the independent
valuation comparison are host checks. The native contracts concern the
two-atom equivalence and the concrete decision laws. Arbitrary lists
of string-keyed rows, extraction from GST documents, and a proof of
correspondence between Lean and Verum remain open.
