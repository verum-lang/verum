//! Constructive existential proofs in the scoped logical profile.
use std::path::Path;
use verum_proof::{
    admission::{self, Judgment},
    process,
    proof_checker::{Level, Term},
    proof_checker_nbe,
};
use verum_source_proof::{
    PROFILE, SourceOutcome, SourceReport, SourceRequest, WORKER_LIMITS, replay,
};

fn request(source: &str) -> SourceRequest {
    SourceRequest {
        profile: PROFILE.into(),
        declaration: "t".into(),
        source: source.into(),
    }
}

fn check(source: &str, expected: SourceOutcome) -> SourceReport {
    let input = request(source);
    let report = replay(&serde_json::to_vec(&input).unwrap());
    assert_eq!(
        report.validate_for(&input),
        Ok(expected),
        "{source}\n{report:?}"
    );
    if expected != SourceOutcome::Verified {
        assert!(report.judgment.is_none());
        assert!(report.native.is_none());
        assert!(
            report
                .diagnostic_span
                .as_ref()
                .unwrap()
                .matches_source(source)
        );
    }
    report
}

fn verified(source: &str) -> Judgment {
    let judgment = check(source, SourceOutcome::Verified).judgment.unwrap();
    judgment.certificate.verify().unwrap();
    proof_checker_nbe::verify_certificate(&judgment.certificate).unwrap();
    let bytes = serde_json::to_vec(&judgment).unwrap();
    assert!(admission::replay(&bytes).accepted);
    judgment
}

fn ill_typed(source: &str) {
    let report = check(source, SourceOutcome::Rejected);
    assert_eq!(
        report.diagnostic.unwrap().code,
        "ill_typed_source",
        "{source}"
    );
}

const PACK: &str = "theorem t<universe u,universe v>(
    A:Type(u),P:fn(A)->Type(v),x:A,y:A,p:P(x)):
    exists a:A. P(a) proof = (x,p);";

#[test]
fn pair_is_checked_at_the_chosen_witness_across_universes() {
    let judgment = verified(PACK);
    let domains = [
        Term::Universe(Level::Var("level_0".into())),
        Term::pi(Term::var(0), Term::Universe(Level::Var("level_1".into()))),
        Term::var(1),
        Term::var(2),
        Term::app(Term::var(2), Term::var(1)),
    ];
    let goal = Term::sigma(Term::var(4), Term::app(Term::var(4), Term::var(0)));
    let statement = domains
        .iter()
        .rev()
        .fold(goal, |b, d| Term::pi(d.clone(), b));
    let close = |term| {
        domains
            .iter()
            .rev()
            .fold(term, |b, d| Term::lam(d.clone(), b))
    };
    assert_eq!(judgment.statement, statement);
    assert_eq!(judgment.certificate.claimed_type, statement);
    assert_eq!(
        judgment.certificate.term,
        close(Term::pair(Term::var(2), Term::var(0)))
    );
    // The bound x in the family shadows only inside that family.
    let renamed = verified(&PACK.replace("a:A. P(a)", "x:A. P(x)"));
    assert_eq!(renamed.statement, statement);
    assert_eq!(renamed.certificate.term, judgment.certificate.term);
    for changed in [
        PACK.replace("(x,p)", "(y,p)"),
        PACK.replace("(x,p)", "(p,x)"),
        PACK.replace("(x,p)", "x"),
        PACK.replace("P(a)", "P(y)"),
        PACK.replace("P(a)", "a"),
    ] {
        ill_typed(&changed);
    }
    let escaped = check(&PACK.replace("(x,p)", "(a,p)"), SourceOutcome::Rejected);
    assert_eq!(
        escaped.diagnostic.unwrap().code,
        "unbound_or_duplicate_binder"
    );

    let mut forged = judgment;
    forged.certificate.term = close(Term::pair(Term::var(1), Term::var(0)));
    assert!(forged.certificate.verify().is_err());
    assert!(proof_checker_nbe::verify_certificate(&forged.certificate).is_err());
    assert!(!admission::replay(&serde_json::to_vec(&forged).unwrap()).accepted);
}

const PROJECT: &str = "theorem t(A:Type,P:fn(A)->Type,x:A,B:Type,f:fn<a:meta A>(P(a))->B):
    (exists z:A. P(z)) implies B proof { intro(h); exact(f(h.0,h.1)); }";

#[test]
fn second_projection_uses_the_first_projection_of_the_same_pair() {
    let judgment = verified(PROJECT);
    let mut body = &judgment.certificate.term;
    for _ in 0..6 {
        let Term::Lam(_, rest) = body else {
            panic!("missing binder")
        };
        body = rest;
    }
    assert_eq!(
        *body,
        Term::app(
            Term::app(Term::var(1), Term::fst(Term::var(0))),
            Term::snd(Term::var(0)),
        )
    );
    for changed in [
        PROJECT.replace("h.0", "x"),
        PROJECT.replace("h.0,h.1", "h.1,h.0"),
        PROJECT.replace("h.1", "x.1"),
        PROJECT.replace("h.1", "h.2"),
    ] {
        ill_typed(&changed);
    }
}

#[test]
fn tuple_indices_never_wrap_to_the_first_projection() {
    let boundary = check(
        &PROJECT.replace("h.0", "h.4294967295"),
        SourceOutcome::Rejected,
    );
    let diagnostic = boundary.diagnostic.unwrap();
    assert_eq!(diagnostic.code, "ill_typed_source");
    assert!(diagnostic.message.contains("4294967295"));
    for index in ["4294967296", "9223372036854775808", "18446744073709551616"] {
        let changed = PROJECT.replace("h.0", &format!("h.{index}"));
        let report = check(&changed, SourceOutcome::Rejected);
        assert_eq!(report.diagnostic.unwrap().code, "source_parse_error");
        let span = report.diagnostic_span.unwrap();
        assert_eq!(&changed[span.start as usize..span.end as usize], index);
    }
}

#[test]
fn successive_existentials_bind_each_domain_after_preceding_indices() {
    let source = "theorem t(A:Type,P:fn(A)->Type,z:A,p:P(z)):
        exists (x:A,u:P(x)). u == u proof = (z,(p,@builtin_refl(p)));";
    let judgment = verified(source);
    let nested = verified(&source.replace("exists (x:A,u:P(x)).", "exists x:A. exists (u:P(x))."));
    assert_eq!(judgment.statement, nested.statement);
    assert_eq!(judgment.certificate.term, nested.certificate.term);
    ill_typed(&source.replace("@builtin_refl(p)", "@builtin_refl(z)"));
    let flat = source.replace("(z,(p,@builtin_refl(p)))", "(z,p,@builtin_refl(p))");
    check(&flat, SourceOutcome::Unsupported);
}

#[test]
fn local_pair_and_nested_projections_retain_the_index_in_equality_carriers() {
    let source = "theorem t(A:Type,P:fn(A)->Type):
        (exists (a:A,b:P(a)). b == b) implies (exists z:A. P(z)) proof {
            intro(h);
            have q:exists u:A. P(u) by exact((h.0,h.1.0));
            have eq:q == q by reflexivity;
            have fiber:q.1 == q.1 by reflexivity;
            exact((q.0,q.1));
        }";
    verified(source);
    ill_typed(&source.replace("h.1.0", "h.1.1"));
    ill_typed(&source.replace("q.1 == q.1", "q.1 == q.0"));
}

#[test]
fn applied_local_lemma_preserves_its_declared_dependent_result() {
    let prefix = "theorem t(A:Type,P:fn(A)->Type,x:A,y:A,p:P(x)): exists z:A. P(z)";
    let source = format!(
        "{prefix} proof {{
        have pack:forall i:A. P(i) implies (exists j:A. P(j))
            by intro(i,h), exact((i,h));
        exact(pack(x,p));
    }}"
    );
    let direct = check(&format!("{prefix} proof = (x,p);"), SourceOutcome::Verified);
    let local = check(&source, SourceOutcome::Verified);
    assert_eq!(local.conclusion, direct.conclusion);
    assert_eq!(local.telescope.len(), 5);
    assert_eq!(
        serde_json::to_value(&local.telescope).unwrap(),
        serde_json::to_value(&direct.telescope).unwrap()
    );
    assert_eq!(local.native.unwrap().limits, direct.native.unwrap().limits);
    let judgment = verified(&source);
    assert_eq!(judgment.statement, direct.judgment.unwrap().statement);
    assert_eq!(judgment.certificate.claimed_type, judgment.statement);
    // A precise local type does not supply evidence for any other family.
    let different_family = source
        .replace("P:fn(A)->Type,", "P:fn(A)->Type,Q:fn(A)->Type,")
        .replace("exists z:A. P(z)", "exists z:A. Q(z)");
    ill_typed(&different_family);
    ill_typed(&source.replace("(i,h));", "(y,h));"));
    ill_typed(&source.replace("pack(x,p)", "pack(y,p)"));
    ill_typed(&source.replace("exists j:A. P(j)", "exists j:A. P(x)"));
}

#[test]
fn a_witness_depending_on_the_input_cannot_be_used_as_a_uniform_one() {
    let params = "theorem t(X:Type,Y:Type,R:fn(X,Y)->Type,f:fn(X)->Y,
        z:X,h:fn<x:meta X>()->R(x,f(x))):";
    let source =
        format!("{params}forall i:X. exists j:Y. R(i,j) proof by intro(a); exact((f(a),h(a)));");
    verified(&source);
    ill_typed(&source.replace("f(a)", "f(z)"));
    ill_typed(&format!(
        "{params}exists j:Y. forall i:X. R(i,j) proof = (f(z),h);"
    ));
}

#[test]
fn identity_elimination_transports_the_family_and_rebinds_its_local_witness() {
    let source = "theorem t(A:Type,R:fn(A,A)->Type,a:A,b:A,e:Path<A>(a,b)):
        (exists z:A. R(z,b)) implies (exists z:A. R(z,a))
        proof by intro(h); induction e; exact((h.0,h.1));";
    verified(source);
    ill_typed(&source.replace("induction e;", ""));
    ill_typed(&source.replace("R(z,a)", "R(a,z)"));
    let rewrite = "theorem t(A:Type,R:fn(A,A)->Type,a:A,b:A,e:Path<A>(a,b),q:R(a,b)):
        exists z:A. R(z,a) proof by rewrite(e); exact((a,q));";
    verified(rewrite);
    ill_typed(&rewrite.replace("rewrite(e);", ""));
}

#[test]
fn quantification_requires_explicit_unrestricted_domains() {
    for binding in ["a,b:A", "(a:A in x)", "(a:A where a == x)"] {
        check(
            &PACK.replace("a:A.", &format!("{binding}.")),
            SourceOutcome::Unsupported,
        );
    }
}

#[test]
fn worker_preserves_the_exact_family_and_refuses_excessive_telescope_depth() {
    let mut binders = verum_common::List::new();
    // Two declaration binders leave exactly this many layers for the witness.
    let layers = admission::MAX_DEPTH - 2;
    for i in 0..layers {
        binders.push(format!("x{i}:A"));
    }
    let nested = format!(
        "theorem t(A:Type,x:A):exists ({}). A proof = {}x{};",
        binders.join(","),
        "(x,".repeat(layers),
        ")".repeat(layers)
    );
    let deep = format!(
        "theorem t(A:Type,x:A):exists ({},y:A). A proof = x;",
        binders.join(",")
    );
    let projections = format!(
        "theorem t(A:Type,x:A):A proof=x{};",
        ".0".repeat(admission::MAX_DEPTH + 1)
    );
    for (source, outcome) in [
        (PACK, SourceOutcome::Verified),
        (&nested, SourceOutcome::Verified),
        (&PACK.replace("(x,p)", "(y,p)"), SourceOutcome::Rejected),
        (&deep, SourceOutcome::Inconclusive),
        (&projections, SourceOutcome::Inconclusive),
    ] {
        let input = request(source);
        let bytes = process::run_worker_with_limits(
            Path::new(env!("CARGO_BIN_EXE_verum-source-replay")),
            "--worker",
            &serde_json::to_vec(&input).unwrap(),
            WORKER_LIMITS,
        )
        .unwrap();
        let (report, actual) = SourceReport::decode_for(&bytes, &input).unwrap();
        assert_eq!(actual, outcome, "{report:?}");
        if source == nested {
            let mut term = &report.judgment.as_ref().unwrap().certificate.term;
            while let Term::Lam(_, body) = term {
                term = body;
            }
            for _ in 0..layers {
                let Term::Pair(witness, tail) = term else {
                    panic!("missing nested pair")
                };
                assert_eq!(**witness, Term::var(0));
                term = tail;
            }
            assert_eq!(*term, Term::var(0));
        } else if outcome == SourceOutcome::Verified {
            assert_eq!(report.judgment.unwrap().statement, verified(PACK).statement);
        } else {
            assert!(report.judgment.is_none());
            let code = report.diagnostic.unwrap().code;
            assert_eq!(
                code,
                if outcome == SourceOutcome::Rejected {
                    "ill_typed_source"
                } else {
                    "structural_limit"
                }
            );
        }
    }
}
