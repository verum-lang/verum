# Constructive interpretation of GST grounding proofs

The target is `goal:grounding:obstruction` for arbitrary `V : Type 0`.
Every object may have arbitrarily many alternative rules. Each rule requires
all the premises in a nonempty finite list. Given decidability of membership
in the least closure, a vertex lies outside that closure exactly when it
belongs to a blocked family. Every member of such a family is outside the
roots and **every** rule for it has a premise in the family.

## Reproduction

Use Python 3.11 or newer, Lean 4.35.0 and a matching pair of Verum binaries
with dependent pairs in the source proof profile. Set `GST` to the local GST
checkout and `BIN` to the directory containing `verum-source-replay` and
`verum-proof`. Run from the Verum repository.

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 python3 -B \
  crates/verum_source_proof/tests/gst_grounding_bridge/check.py "$GST" "$BIN"
```

The reference file is `tests/Grounding.lean` at GST revision
`279c56f8a410b6dffebd0e93d9bed243ab52bd25ad6cda011e131b0407010608`.
Its SHA-256 is
`4dd4c94c14583151b4a90f2c499d790e86e8bc2c578c5bb7932f1eae7e7ee01b`.
The driver checks that digest before extracting the six theorem headers
and the definitions of the system, stages, grounding, closure, justification
and blocking. It takes no GST proof bodies. Definitions retain their universe
parameter. The theorem headers are checked with the section variable
`V : Type`, so higher universes remain open.

The shared exporter submits `gst_grounding/{stages,grounding}.vr` to the
direct `verum-source-pi-id/1` worker, checks the source digest and span,
reconstructs each closed Pi type and replays the judgment through a
supervised `verum-native/1` process. The driver checks that the elaborator
and checker identities agree across the six exports. It prints the identities
and the digest of the generated Lean input. The caller supplies the binaries.
This check does not authenticate their origin or supervise the source worker
as a separate admission service.

Lean runs with `-j1` on the exported declarations and the interpretation
in `Bridge.lean.in`, importing only `Init`. All six exported proof terms
have empty axiom lists. Each resulting GST theorem depends only on
`propext`. The driver rejects any other audit result, including missing
entries. No classical choice or extra decidability instance is required.

## Connecting data and propositions

A slot identifies an occurrence of a vertex in a premise list, including
repeated entries. Erasure gives list membership. Membership gives a
`Nonempty` slot. List induction combines a finite family of such existences
into a `Nonempty` tuple of data. The construction never extracts an arbitrary
value of a type from a propositional existential.

| Verum declaration | GST theorem | Interpretation checked by Lean |
|---|---|---|
| `common_stage` | `common_stage` | A tree at step zero records a root. At a successor it either retains the previous tree or records a licensed rule with a child per slot. Lean proves that the existence of such a tree is equivalent to stage membership. The export combines children at a common stage using maximum and weakening. |
| `least_closure` | `least` | Stage data consist of a natural number and a tree. The export supplies both closure laws and the eliminator into an arbitrary closed predicate. Propositions enter the eliminator through `PLift`. |
| `obstruction` | `obstruction`, forward | Decidability of grounding supplies the two branches of the exported search. The blocked predicate in Lean is inhabitation of the returned family. For each licensed rule the export produces a vertex, its slot and evidence of blocking. |
| `no_bootstrap` | `no_bootstrap` and the reverse of `obstruction` | The export consumes derivations with local evidence routing each blocked head to a blocked input. A constructive double-negation argument supplies just the evidence needed for a contradiction. |
| `no_roots` | `no_roots` | Pattern matching on each list produces its first slot. The empty case contradicts the system's nonempty rule requirement. |
| `certificate` | `certificate` | The export uses natural-number rank induction and an auxiliary rule family. The interpretation proves that this extension preserves and reflects grounding. |

### Local evidence for a negative conclusion

A GST blocking hypothesis gives *existence* of a blocked premise for each
applicable rule. A function selecting one simultaneously for every rule would
require more data. Instead, `routeExists` shows that a single annotated rule
cannot be refuted. If a refutation is supplied, offer the rule with a
function that takes evidence that its head is blocked. Under that hypothesis
a blocked premise exists. Inside the contradiction one can use that premise
to build an annotated rule, contradicting the refutation. The function follows
by empty elimination. Finite list induction and least closure propagate
this double negation to a derivation. The exported `no_bootstrap` refutes
each such derivation, completing the contradiction directly.

### A conservative rule family for rank certificates

For a marked vertex $x$, add an auxiliary rule requiring every marked vertex
of strictly smaller rank. Its family of inputs can be infinite. Only the
auxiliary typed derivations use this rule. All original rules remain in
place, so ordinary grounding implies existence of an extended derivation.
For the converse, fold each extended derivation into ordinary grounding.
At an auxiliary rule, the supplied GST justification either gives a root
or exhibits an original rule whose finite premises are marked and strictly
lower. The fold already supplies ordinary grounding for each of them. This
proves conservativity without any assumption that the family of alternatives
is finite. The auxiliary rule makes the input to the exported rank proof
constructible without a global choice of a preferred rule.

## Controls and limits

The driver removes all six exported functions from their call sites and
requires a Lean error at each application. Separate mutations weaken the
all-rules and all-premises conditions, allow empty rules, replace strict
rank decrease by nonincrease and supply decidability only for roots.
Each must fail at its designated use. These are tests of the interpretation.
Source-level mutations are exercised by the `gst_grounding` Cargo test.

This is a Lean check of six instantiated Verum terms together with explicit
Lean arguments connecting their carriers to the GST definitions. The result
does not establish a general equivalence of type theories, an automatic
translation of arbitrary proof terms, or a native Verum implementation of
all the concrete GST definitions.
