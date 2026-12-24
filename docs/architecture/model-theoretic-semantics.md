# Model-Theoretic Semantics of Protocols

A protocol declares operations and laws. An implementation chooses concrete
operations. To establish that it is a model, each law must hold for those
operations. A successful type check establishes the method signatures.
Use the verification report to determine which laws were proved.

## A law at an implementation site

The monoid fixture in
[the protocol verification suite](../../crates/verum_verification/tests/wave2_verification_hardening.rs)
isolates the left identity law.

```verum
type Monoid is protocol {
    fn empty() -> Self;
    fn combine(a: Self, b: Self) -> Self;
    axiom left_identity(a: Self) ensures combine(empty(), a) == a;
};

type Sum is { v: Int };

implement Monoid for Sum {
    fn empty() -> Sum { Sum { v: 0 } }
    fn combine(a: Sum, b: Sum) -> Sum { Sum { v: a.v + b.v } }
    proof left_identity by auto;
}
```

Expanding the two methods and comparing the single record field gives
`0 + a.v == a.v`. Changing the identity to `Sum { v: 1 }` changes the
obligation to `1 + a.v == a.v`. The assignment `a.v = 0` refutes it. The
fixture checks both implementations through the protocol verifier and the
SMT pass. Associativity and right identity would require their own laws.

## Call graph

```text
CompilationPipeline::verify_impl_axioms_for_module
  find_protocol_decl
  proof_verification::verify_impl_axioms
    verify_impl_protocol_axioms ────────┐
                                       ├─ verify_single_impl
SmtVerificationPass::run               │    instantiate_and_reduce
  verify_module_protocol_axioms        │    discharge_with_tactic
    collect_and_verify_impls ──────────┘      TacticEvaluator
```

The compiler resolves each protocol from the current module or the loaded
module registry. It gathers the current module's record fields once, on first
use. It passes the session SMT timeout and disables admissions. The SMT pass
collects declarations and implementations within the supplied module and
uses its own timeout and admission policy. Admissions are disabled by default.

Both paths call the [same verifier](../../crates/verum_verification/src/protocol_axioms.rs)
for each resolved pair. They can see different sets of declarations. In
particular, a standalone module check can omit an implementation if its
protocol is only declared in another module. Check the expected obligation
count as well as the verdict. An empty report has no failed obligations.

## From an axiom to a verdict

1. The verifier gathers method bodies and constants from the implementation.
   It substitutes arguments into supported expressions, reduces record
   projections and expands structural comparisons of record literals.
2. Each declared axiom produces an instantiated proposition. One matching
   `proof name by tactic;` selects the supplied tactic. An omitted clause
   selects `auto`. Duplicate clauses for an axiom fail the obligation.
3. The [tactic evaluator](../../crates/verum_verification/src/tactic_evaluation.rs)
   must finish with **zero open goals**. For example, `split` on a conjunction
   creates two goals. Even if both are true, a bare `split` leaves the proof
   incomplete. A failing explicit tactic keeps its failure. Strict mode also
   rejects `admit` and `sorry` inside tactic combinators.
4. Each proof clause naming an undeclared law adds a separate failed outcome.

## Diagnostic form

The compiler emits a warning at the proof name if the implementation supplied
a clause. For an implicit proof it points to the axiom declaration. The strict
SMT pass records each unsuccessful outcome as an invalid verification
condition and fails the pass.

| Outcome | Compiler diagnostic | Meaning |
|---|---|---|
| `Discharged` | None | The tactic closed every goal. |
| `Refuted` | `W0504` | Inspect the reason for a counterexample, open goal, duplicate clause, timeout or unsupported proof. |
| `DisallowedAdmit` | `W0504` | Strict checking rejected an incomplete tactic. |
| `UnknownProofClause` | `W0503` | The named law does not belong to this protocol. |

A timeout or unsupported translation leaves the law unproved. Only an actual
counterexample shows a failing input. A tactic outcome carries the name of
the tactic and its verdict. It does not supply a kernel proof certificate.

## Coverage

Concrete method reduction supports expression bodies and simple blocks with
identifier bindings and a final expression or return. Expansion is bounded.
Arbitrary control flow and dependent associated-type elaboration are outside
this reduction. The compiler and SMT pass retain their own protocol lookup
rules, so cross-module declarations and ambiguous names require particular care.

[Compiler regression tests](../../crates/verum_compiler/tests/theorem_statement_authority.rs)
compare the two paths for open and completed proofs, missing and duplicate
clauses, and direct and nested admissions. The
[compiler diagnostic adapter](../../crates/verum_compiler/src/pipeline/impl_axioms.rs)
and the [SMT pass](../../crates/verum_verification/src/passes/smt.rs) consume
the same outcome types.
