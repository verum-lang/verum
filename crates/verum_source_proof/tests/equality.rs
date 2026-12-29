use verum_common::List;
use verum_proof::proof_checker::{Certificate, Term};
use verum_source_proof::{PROFILE, SourceReport, SourceRequest, replay, sha256};

fn check(source: &str, declaration: &str) -> SourceReport {
    replay(
        &serde_json::to_vec(&SourceRequest {
            profile: PROFILE.into(),
            source: source.into(),
            declaration: declaration.into(),
        })
        .unwrap(),
    )
}

fn accepts(source: &str, declaration: &str) -> Certificate {
    let report = check(source, declaration);
    assert_eq!(report.status, "verified", "{source}\n{report:?}");
    assert_eq!(report.source.sha256, sha256(source.as_bytes()));
    let judgment = report.judgment.unwrap();
    assert!(verum_proof::admission::replay(&serde_json::to_vec(&judgment).unwrap()).accepted);
    judgment.certificate
}

#[test]
fn explicit_path_in_a_proposition_uses_the_declared_fibre() {
    let source = "theorem t(a:Type,p:fn(a)->Type,x:a,y:a,u:p(x),v:p(x),h:Path<p(x)>(u,v)):Path<p(x)>(u,v) proof=h;";
    let proof = accepts(source, "t");
    let inferred = accepts(
        &source.replace("):Path<p(x)>(u,v) proof", "):u==v proof"),
        "t",
    );
    assert_eq!(proof.claimed_type, inferred.claimed_type);
    assert_eq!(proof.term, inferred.term);
    for changed in [
        source.replace("):Path<p(x)>(u,v) proof", "):Path<p(y)>(u,v) proof"),
        source.replace("):Path<p(x)>(u,v) proof", "):Path<p(x)>(v,u) proof"),
        source.replace("):Path<p(x)>(u,v) proof", "):Path<p(x)>(u) proof"),
    ] {
        let result = check(&changed, "t");
        assert_eq!(result.status, "rejected", "{result:?}");
        assert!(result.judgment.is_none());
    }
    let shadowed = "theorem t(a:Type,x:a,Path:fn(a,a)->Type):Path<a>(x,x) proof by reflexivity;";
    assert_eq!(check(shadowed, "t").status, "unsupported");
}

const TRANSPORT: &str = include_str!("fixtures/transport.vr");
const QUANTIFIED: &str = include_str!("fixtures/quantified_symmetry.vr");
const IDENTITY_INDUCTION: &str = include_str!("fixtures/identity_induction.vr");
const DEPENDENT_LOCAL: &str = include_str!("fixtures/dependent_local_induction.vr");
const PROOF_LOCAL: &str = "theorem t(a:Type,x:a,family:fn<y:meta a>(Path<a>(x,y))->Type,y:a,path:Path<a>(x,y),value:family(y,path)):family(x,@builtin_refl(x)) proof by induction path; exact(value);";
const TRANSITIVE_LOCALS: &str = "theorem t(a:Type,p:fn(a)->Type,x:a,y:a,path:Path<a>(x,y),value:p(y),witness:Path<p(y)>(value,value),f:fn<t:meta p(y)>(Path<p(y)>(t,t))->a):f(value,witness)==f(value,witness) proof by induction path; reflexivity;";
const INTRO_LOCAL: &str = "theorem t(a:Type,p:fn(a)->Type,x:a):forall y:a. forall path:Path<a>(x,y). forall value:p(y). p(x) proof by intro(y,path,value); cases path; exact(value);";
const NESTED_LOCAL: &str = "theorem t(a:Type,p:fn(a)->Type,x:a,y:a,z:a,path:Path<a>(x,y),next:Path<a>(y,z),value:p(z)):p(x) proof by induction path; induction next; exact(value);";
const SYMMETRY: &str =
    "theorem t(a:Type,x:a,y:a,h:Path<a>(x,y)):y==x proof by rewrite(h); reflexivity;";
const CHAIN: &str = "theorem t(a:Type,x:a,y:a,z:a,h:Path<a>(x,y),k:Path<a>(y,z)):x==z proof by { rewrite(h); { rewrite(k); reflexivity; } };";
const CONGRUENCE: &str = "theorem t(a:Type,b:Type,f:fn(a)->b,x:a,y:a,h:Path<a>(x,y)):f(x)==f(y) proof by rewrite(h); reflexivity;";
const INTRO: &str = "theorem t(a:Type,x:a):forall y:a. forall (h:Path<a>(x,y)). y==x proof by intro(value,equality); rewrite(equality); reflexivity;";
const FAMILY: &str = "theorem t(a:Type,p:fn(a)->Type,x:a,y:a,h:Path<a>(x,y)):forall (z:p(x)). p(y) proof by rewrite(h); intro(value); exact(value);";

fn proof_body(term: &mut Term) -> &mut Term {
    match term {
        Term::Lam(_, body) => proof_body(body),
        _ => term,
    }
}

#[test]
fn full_identity_induction_preserves_the_endpoint_and_proof_in_its_statement() {
    let cert = accepts(IDENTITY_INDUCTION, "identity_induction");
    // Independent oracle: A, x:A, family:(y:A)->Id(A,x,y)->Type,
    // base:family(x,refl(x)), y:A, path:Id(A,x,y).
    let app2 = |f, x, p| Term::app(Term::app(f, x), p);
    let domains = [
        Term::universe(0),
        Term::var(0),
        Term::pi(
            Term::var(1),
            Term::pi(
                Term::id_ty(Term::var(2), Term::var(1), Term::var(0)),
                Term::universe(0),
            ),
        ),
        app2(Term::var(0), Term::var(1), Term::refl(Term::var(1))),
        Term::var(3),
        Term::id_ty(Term::var(4), Term::var(3), Term::var(0)),
    ];
    let expected = domains.iter().rev().fold(
        app2(Term::var(3), Term::var(1), Term::var(0)),
        |body, domain| Term::pi(domain.clone(), body),
    );
    assert_eq!(cert.claimed_type, expected);
    let mut cloned = cert.clone();
    assert!(matches!(proof_body(&mut cloned.term), Term::IdElim { .. }));
    let cases = accepts(
        &IDENTITY_INDUCTION.replace("induction path", "cases path"),
        "identity_induction",
    );
    assert_eq!(cases.term, cert.term);
    let renamed = IDENTITY_INDUCTION
        .replace("family", "motive")
        .replace("base", "seed")
        .replace("path", "equality");
    assert_eq!(accepts(&renamed, "identity_induction").term, cert.term);
    accepts(
        "theorem t<universe u,universe v>(a:Type(u),x:a,family:fn<y:meta a>(Path<a>(x,y))->Type(v),base:family(x,@builtin_refl(x)),y:a,path:Path<a>(x,y)):family(y,path) proof by induction path; assumption;",
        "t",
    );
    accepts(
        "theorem t(a:Type,x:a):forall y:a. forall path:Path<a>(x,y). y==x proof by intro(y,path); induction path; reflexivity;",
        "t",
    );
    accepts(
        "theorem t(a:Type,x:a):forall y:a. forall path:Path<a>(x,y). y==x proof by intro(y,path); cases path; reflexivity;",
        "t",
    );
}

#[test]
fn identity_induction_rejects_k_and_wrong_fibres() {
    for source in [
        "theorem t(a:Type,x:a,path:Path<a>(x,x)):path==@builtin_refl(x) proof by induction path; reflexivity;",
        "theorem t(a:Type,x:a,y:a,path:Path<a>(x,y),other:Path<a>(x,y)):path==other proof by induction path; reflexivity;",
        "theorem t(a:Type,x:a,y:a,path:Path<a>(x,y)):x==y proof by induction path;",
        "theorem t(a:Type,x:a):x==x proof by exact(@builtin_refl());",
        "theorem t(a:Type,x:a):x==x proof by exact(@builtin_refl(x,x));",
    ] {
        let report = check(source, "t");
        assert_eq!(report.status, "rejected", "{source}\n{report:?}");
        assert!(report.judgment.is_none());
    }
    // Supplying the conclusion as an explicit premise is a conditional
    // identity theorem, even when that premise depends on the eliminated path.
    let conditional = IDENTITY_INDUCTION
        .replace("base: family(x, @builtin_refl(x)),", "")
        .replace(
            "path: Path<a>(x, y)",
            "path: Path<a>(x, y), base: family(y, path)",
        );
    accepts(&conditional, "identity_induction");
    let wrong = IDENTITY_INDUCTION.replace("exact(base)", "exact(y)");
    assert_eq!(check(&wrong, "identity_induction").status, "rejected");
    for source in [
        "theorem t(a:Type,x:a):x==x proof by induction x; reflexivity;",
        "theorem t(a:Type,x:a):x==x proof by exact(@builtin_trust(x));",
    ] {
        assert_eq!(check(source, "t").status, "unsupported");
    }
    for tactic in [
        "induction path",
        "induction(path)",
        "cases path",
        "cases(path)",
    ] {
        let source = format!(
            "theorem t(a:Type,x:a,path:Path<a>(x,x)):path==@builtin_refl(x) proof by {tactic}; reflexivity;"
        );
        let report = check(&source, "t");
        assert_eq!(report.status, "rejected");
        let span = report.diagnostic_span.unwrap();
        assert_eq!(&source[span.start as usize..span.end as usize], "path");
        assert_eq!(span.start as usize, source.rfind("path").unwrap());
    }
}

#[test]
fn dependent_locals_are_quantified_then_reapplied_without_changing_the_statement() {
    let cert = accepts(DEPENDENT_LOCAL, "transport_local");
    // A, P:A->Type, x:A, y:A, value:P(y), path:Id(A,x,y).
    let domains = [
        Term::universe(0),
        Term::pi(Term::var(0), Term::universe(0)),
        Term::var(1),
        Term::var(2),
        Term::app(Term::var(2), Term::var(0)),
        Term::id_ty(Term::var(4), Term::var(2), Term::var(1)),
    ];
    let expected_type = domains
        .iter()
        .rev()
        .fold(Term::app(Term::var(4), Term::var(3)), |body, domain| {
            Term::pi(domain.clone(), body)
        });
    let motive = Term::lam(
        Term::var(5),
        Term::lam(
            Term::id_ty(Term::var(6), Term::var(4), Term::var(0)),
            Term::pi(
                Term::app(Term::var(6), Term::var(1)),
                Term::app(Term::var(7), Term::var(6)),
            ),
        ),
    );
    let term = Term::app(
        Term::id_elim(
            motive,
            Term::lam(Term::app(Term::var(4), Term::var(3)), Term::var(0)),
            Term::var(0),
        ),
        Term::var(1),
    );
    let expected_term = domains
        .iter()
        .rev()
        .fold(term, |body, domain| Term::lam(domain.clone(), body));
    assert_eq!(cert.claimed_type, expected_type);
    assert_eq!(cert.term, expected_term);
}

#[test]
fn local_telescopes_preserve_transitive_dependencies_introductions_and_shadowing() {
    for source in [
        PROOF_LOCAL,
        TRANSITIVE_LOCALS,
        INTRO_LOCAL,
        NESTED_LOCAL,
        "theorem t(a:Type,p:fn(a)->Type,y:a,value:p(y),x:a,path:Path<a>(x,y)):p(x) proof by induction path; exact(value);",
        "theorem t(a:Type,p:fn(a)->Type,x:a,y:a,path:Path<a>(x,y)):forall value:p(y). forall value:a. a proof by intro(value,value); induction path; exact(value);",
        "theorem t<universe u,universe v>(a:Type(u),p:fn(a)->Type(v),x:a,y:a,path:Path<a>(x,y),value:p(y)):p(x) proof by induction path; exact(value);",
    ] {
        accepts(source, "t");
    }
    for source in [
        "theorem t(a:Type,p:fn(a)->Type,x:a,y:a,z:a,path:Path<a>(x,y),value:p(z)):p(x) proof by induction path; exact(value);",
        "theorem t(a:Type,p:fn(a)->Type,x:a,y:a,path:Path<a>(x,y)):forall value:p(y). forall value:a. p(x) proof by intro(value,value); induction path; exact(value);",
    ] {
        let report = check(source, "t");
        assert_eq!(report.status, "rejected", "{report:?}");
        assert!(report.judgment.is_none());
    }
}

#[test]
fn transport_has_the_exact_dependent_statement_and_kernel_term() {
    let cert = accepts(TRANSPORT, "transport");
    // Independent de Bruijn oracle: A, P:A->Type, x:A, y:A,
    // equality:Id(A,x,y), value:P(x). The conclusion is P(y).
    let domains = [
        Term::universe(0),
        Term::pi(Term::var(0), Term::universe(0)),
        Term::var(1),
        Term::var(2),
        Term::id_ty(Term::var(3), Term::var(1), Term::var(0)),
        Term::app(Term::var(3), Term::var(2)),
    ];
    let expected = domains
        .iter()
        .rev()
        .fold(Term::app(Term::var(4), Term::var(2)), |body, domain| {
            Term::pi(domain.clone(), body)
        });
    assert_eq!(cert.claimed_type, expected);
    let mut body = &cert.term;
    for _ in domains {
        let Term::Lam(_, next) = body else {
            panic!("missing binder")
        };
        body = next;
    }
    assert_eq!(
        *body,
        Term::j(
            Term::lam(Term::var(5), Term::app(Term::var(5), Term::var(0))),
            Term::var(0),
            Term::var(1)
        )
    );
}

#[test]
fn equality_laws_are_derived_without_axioms_or_theorem_dispatch() {
    for source in [SYMMETRY, CHAIN, CONGRUENCE, INTRO, FAMILY] {
        accepts(source, "t");
    }
    accepts(
        "theorem t<universe u,universe v>(a:Type(u),p:fn(a)->Type(v),x:a,y:a,h:Path<a>(x,y),value:p(y)):p(x) proof by rewrite(h); assumption;",
        "t",
    );
    // Rewrite a compound endpoint, including both copies in the conclusion.
    accepts(
        "theorem t(a:Type,f:fn(a)->a,x:a,y:a,h:Path<a>(f(x),y)):f(x)==y proof by rewrite(h); reflexivity;",
        "t",
    );
}

#[test]
fn introductions_and_rewrites_preserve_shadowing_and_alpha_renaming() {
    let shadowed = "theorem t(a:Type,x:a):forall x:a. forall y:a. forall (h:Path<a>(x,y)). y==x proof by intro(x,y,h); rewrite(h); reflexivity;";
    let renamed = "theorem t(a:Type,outer:a):forall left:a. forall right:a. forall (eq:Path<a>(left,right)). right==left proof by intro(first,second,path); rewrite(path); reflexivity;";
    let a = accepts(shadowed, "t");
    let b = accepts(renamed, "t");
    assert_eq!(a.term, b.term);
    assert_eq!(a.claimed_type, b.claimed_type);
    accepts(
        "theorem t(a:Type):forall x:a. a proof by intro; assumption;",
        "t",
    );
    let report = check(
        "theorem t(a:Type,b:Type,x:a):forall x:b. a proof by intro(x); exact(x);",
        "t",
    );
    assert_eq!(report.status, "rejected");
}

#[test]
fn quantified_dependent_types_do_not_require_extra_parentheses() {
    accepts(QUANTIFIED, "symmetry");
    for source in [INTRO, FAMILY] {
        let bare = source
            .replace("(h:Path<a>(x,y))", "h:Path<a>(x,y)")
            .replace("(z:p(x))", "z:p(x)");
        let grouped = accepts(source, "t");
        let plain = accepts(&bare, "t");
        assert_eq!(plain.term, grouped.term);
        assert_eq!(plain.claimed_type, grouped.claimed_type);
    }
    accepts(
        "theorem t():forall a:Type. forall x:a. a proof by intro(a,x); exact(x);",
        "t",
    );
}

#[test]
fn invalid_proofs_do_not_become_successful_goal_mutations() {
    for source in [
        "theorem t(a:Type,x:a,y:a):x==y proof by reflexivity;",
        "theorem t(a:Type,x:a,y:a):x==y proof by rewrite(x); reflexivity;",
        "theorem t(a:Type,x:a,y:a,z:a,h:Path<a>(x,y)):x==z proof by rewrite(h); reflexivity;",
        "theorem t(a:Type,x:a,y:a,z:a,h:Path<a>(x,y)):z==z proof by rewrite(h); reflexivity;",
        "theorem t(a:Type,x:a,y:a,h:Path<a>(x,y)):x==y proof by rewrite(h);",
        "theorem t(a:Type,x:a):x==x proof by reflexivity; exact(x);",
        "theorem t(a:Type,x:a):x==x proof by {};",
        "theorem t(a:Type,x:a):forall y:a. a proof by intro(y);",
    ] {
        let report = check(source, "t");
        assert_eq!(report.status, "rejected", "{source}\n{report:?}");
        assert!(report.judgment.is_none());
    }
    let wrong_fibre = TRANSPORT.replace("value: p(x)", "value: p(y)");
    assert_eq!(check(&wrong_fibre, "transport").status, "rejected");
}

#[test]
fn a_rewrite_cannot_retype_existing_dependent_values() {
    // Replacing x with a fresh endpoint changes f's argument domain, while
    // z still has type p(x). Even though the final equality is reflexive,
    // the family needed for transport is ill-typed and must be refused.
    let source = "theorem t(a:Type,p:fn(a)->Type,x:a,y:a,h:Path<a>(x,y),z:p(x),f:fn<t:meta a>(p(t))->a):f(x,z)==f(x,z) proof by rewrite(h); reflexivity;";
    let report = check(source, "t");
    assert_eq!(report.status, "rejected", "{report:?}");
    assert!(report.judgment.is_none());
    let span = report.diagnostic_span.unwrap();
    assert_eq!(&source[span.start as usize..span.end as usize], "(h)");
}

const AT_JOINT: &str = "public theorem path_joint(V:Type,z:V,u:V,v:V,p:Path<V>(z,u),q:Path<V>(z,v)):u==v proof by rewrite(p) at q; exact(q);";
const AT_DEPENDENT: &str = "theorem t(a:Type,p:fn(a)->Type,x:a,y:a,h:Path<a>(x,y),q:p(x),w:Path<p(x)>(q,q)):q==q proof by rewrite(h) at q; exact(w);";
const AT_REVERSE: &str = "theorem t(a:Type,x:a,y:a,p:fn(a)->Type,h:Path<a>(x,y),q:p(y)):p(x) proof by rewrite < (h) at q; exact(q);";

#[test]
fn rewriting_a_hypothesis_preserves_the_original_closed_judgment() {
    let mut cert = accepts(AT_JOINT, "path_joint");
    let domains = [
        Term::universe(0),
        Term::var(0),
        Term::var(1),
        Term::var(2),
        Term::id_ty(Term::var(3), Term::var(2), Term::var(1)),
        Term::id_ty(Term::var(4), Term::var(3), Term::var(1)),
    ];
    let expected = domains.into_iter().rev().fold(
        Term::id_ty(Term::var(5), Term::var(3), Term::var(2)),
        |body, domain| Term::pi(domain, body),
    );
    assert_eq!(cert.claimed_type, expected);
    let equivalent = AT_JOINT.replace(
        "by rewrite(p) at q; exact(q);",
        "{ have rev: u == z by rewrite(p), refl; rewrite(rev); exact(q); };",
    );
    assert_eq!(accepts(&equivalent, "path_joint").claimed_type, expected);
    assert_eq!(cert.term, accepts(&AT_JOINT.replace('q', "local"), "path_joint").term);
    let Term::App(elim, arg) = proof_body(&mut cert.term) else { panic!("missing original argument") };
    assert_eq!(**arg, Term::var(0));
    assert!(matches!(elim.as_ref(), Term::IdElim { .. }));
    for mutation in 0..3 {
        let mut forged = cert.clone();
        let Term::App(elim, arg) = proof_body(&mut forged.term) else { unreachable!() };
        let Term::IdElim { base, scrutinee, .. } = elim.as_mut() else { unreachable!() };
        let Term::Lam(_, branch) = base.as_mut() else { panic!("missing transported hypothesis") };
        match mutation {
            0 => **arg = Term::var(1), // p instead of q
            1 => **branch = Term::var(1), // stale outer q instead of the branch variable
            _ => **scrutinee = Term::var(1), // original path instead of its inverse
        }
        assert!(forged.verify().is_err());
        assert!(verum_proof::proof_checker_nbe::verify_certificate(&forged).is_err());
    }
}

#[test]
fn rewriting_a_hypothesis_transports_only_its_dependent_telescope() {
    for source in [
        AT_DEPENDENT,
        AT_REVERSE,
        // The target can be introduced locally and shadow an earlier value.
        "theorem t(a:Type,x:a,y:a,p:fn(a)->Type,h:Path<a>(x,y),q:a):forall q:p(x). p(y) proof by intro(q); rewrite(h) at q; exact(q);",
        // r and the goal share x with q but are independent of q.
        "theorem t(a:Type,x:a,y:a,p:fn(a)->Type,h:Path<a>(x,y),q:p(x),r:p(x)):p(x) proof by rewrite(h) at q; exact(r);",
        "theorem t(a:Type,x:a,y:a,p:fn(a)->Type,h:Path<a>(x,y),q:p(x)):p(y) proof { have local: p(x) by exact(q); rewrite(h) at local; exact(local); };",
        "theorem t(a:Type,x:a,y:a,p:fn(a)->Type,h:Path<a>(x,y),q:p(x),w:Path<p(x)>(q,q),f:fn(Path<p(x)>(q,q))->p(x)):p(y) proof by rewrite(h) at q; exact(f(w));",
    ] {
        accepts(source, "t");
    }
    for source in [
        AT_JOINT.replace("exact(q)", "exact(p)"),
        AT_JOINT.replace("rewrite(p)", "rewrite < (p)"),
        AT_JOINT.replace("rewrite(p)", "rewrite(z)"),
    ] {
        let report = check(&source, "path_joint");
        assert_eq!(report.status, "rejected", "{source} {report:?}");
        assert!(report.judgment.is_none());
    }
    for source in [
        "theorem t(a:Type,x:a,y:a,p:fn(a)->Type,h:Path<a>(x,y),q:p(x),r:p(x)):p(y) proof by rewrite(h) at q; exact(r);",
        "theorem t(a:Type,x:a,y:a,p:fn(a)->Type,h:Path<a>(x,y),q:p(x)):forall q:a. p(y) proof by intro(q); rewrite(h) at q; assumption;",
        // A fixed value cannot silently acquire type p(endpoint).
        "theorem t(a:Type,x:a,y:a,p:fn(a)->Type,h:Path<a>(x,y),z:p(x),q:Path<p(x)>(z,z)):x==x proof by rewrite(h) at q; reflexivity;",
        "theorem t(a:Type,x:a,y:a,h:Path<a>(x,y),q:Path<a>(x,x)):q==@builtin_refl(x) proof by rewrite(h) at q; reflexivity;",
    ] {
        let report = check(source, "t");
        assert_eq!(report.status, "rejected", "{source} {report:?}");
        assert!(report.judgment.is_none());
    }
}

#[test]
fn local_transport_limits_cover_both_the_family_and_the_continuation() {
    let mixed = |n| AT_JOINT.replace(
        "exact(q)", &format!("{}exact(q)", "rewrite < (p); rewrite(p); ".repeat(n)),
    );
    accepts(&mixed(2), "path_joint");
    // The family grows by eight applications per rewrite. Its depth can
    // exceed the budget even when the continuation still fits.
    let expanding = |n| format!(
        "theorem t(a:Type,f:fn(a)->a,p:fn(a)->Type,x:a,h:Path<a>(x,f(f(f(f(f(f(f(f(x))))))))),q:p(x)):x==x proof by {}reflexivity;",
        "rewrite(h) at q; ".repeat(n),
    );
    accepts(&expanding(2), "t");
    let limit = verum_proof::admission::MAX_DEPTH;
    for (source, name) in [(mixed(limit / 2 + 1), "path_joint"), (expanding(limit / 8 + 1), "t")] {
        let report = check(&source, name);
        assert_eq!(report.status, "inconclusive", "{report:?}");
        assert_eq!(report.diagnostic.unwrap().code, "structural_limit");
        assert!(report.judgment.is_none());
    }
}

#[test]
fn rewriting_the_evidence_itself_is_unsupported_and_spans_are_exact() {
    let source =
        "theorem t(a:Type,x:a,y:a,h:Path<a>(x,y)):x==y proof by rewrite(h) at h; reflexivity;";
    let report = check(source, "t");
    assert_eq!(report.status, "unsupported");
    let span = report.diagnostic_span.unwrap();
    assert_eq!(&source[span.start as usize..span.end as usize], "h");
    let wrong = TRANSPORT.replace("exact(value)", "exact(x)");
    let report = check(&wrong, "transport");
    assert_eq!(report.status, "rejected");
    let span = report.diagnostic_span.unwrap();
    assert_eq!(&wrong[span.start as usize..span.end as usize], "(x)");
}

#[test]
#[ignore = "requires VERUM_LEAN_REPLAY pointing to the independent checker"]
fn independently_replay_source_transports_and_corrupted_certificates() {
    let replay = std::env::var_os("VERUM_LEAN_REPLAY").expect("build verum_replay_checker");
    let mut cases = List::new();
    for (source, name) in [
        (TRANSPORT, "transport"),
        (AT_JOINT, "path_joint"),
        (AT_DEPENDENT, "t"),
        (AT_REVERSE, "t"),
        (QUANTIFIED, "symmetry"),
        (IDENTITY_INDUCTION, "identity_induction"),
        (DEPENDENT_LOCAL, "transport_local"),
        (PROOF_LOCAL, "t"),
        (TRANSITIVE_LOCALS, "t"),
        (INTRO_LOCAL, "t"),
        (NESTED_LOCAL, "t"),
        (SYMMETRY, "t"),
        (CHAIN, "t"),
        (CONGRUENCE, "t"),
        (INTRO, "t"),
        (FAMILY, "t"),
        (include_str!("fixtures/diagonal_substitution.vr"), "diagonal_substitution"),
        (include_str!("fixtures/lawvere_point_surjection.vr"), "lawvere_point_surjection"),
        (include_str!("fixtures/second_incompleteness.vr"), "second_incompleteness"),
        (include_str!("fixtures/collapsing_chain.vr"), "collapsing_chain_factorization"),
        (include_str!("fixtures/collapsing_chain.vr"), "collapsing_chain_factor_unique"),
        (include_str!("fixtures/colimit_comparison.vr"), "colimit_comparison_roundtrip"),
        (include_str!("fixtures/quotient_descent.vr"), "quotient_descent"),
        (include_str!("fixtures/stage_obstruction.vr"), "cocone_forbids_stage_return"),
        (include_str!("fixtures/bounded_stage.vr"), "bounded_stage_has_no_section"),
    ] {
        let certificate = accepts(source, name);
        cases.push((certificate.clone(), true));
        // Retain the complete scope and statement but forge reflexivity in
        // place of transport. All original goals have unequal endpoints or
        // an abstract family: a well-typed reflexivity term is insufficient.
        let mut corrupt = certificate.clone();
        *proof_body(&mut corrupt.term) = Term::refl(Term::var(0));
        cases.push((corrupt, false));
    }
    for mutation in 0..3 {
        let mut cert = accepts(TRANSPORT, "transport");
        let Term::J {
            motive,
            base,
            scrutinee,
        } = proof_body(&mut cert.term)
        else {
            panic!("transport constructor")
        };
        match mutation {
            0 => **scrutinee = Term::refl(Term::var(2)), // y=y cannot transport P(x).
            1 => **base = Term::var(2),                  // y:A is not evidence of P(x).
            2 => **motive = Term::lam(Term::var(5), Term::var(6)), // constant A is not P.
            _ => unreachable!(),
        }
        cases.push((cert, false));
    }
    for mutation in 0..4 {
        let mut cert = accepts(DEPENDENT_LOCAL, "transport_local");
        let body = proof_body(&mut cert.term);
        let Term::App(elimination, argument) = body else {
            panic!("local application")
        };
        if mutation == 0 {
            *body = (**elimination).clone(); // Omitting a generalized premise is not a proof.
        } else if mutation == 1 {
            **argument = Term::var(2); // Endpoint y is not the original P(y) value.
        } else {
            let Term::IdElim { base, .. } = elimination.as_mut() else {
                panic!("induction")
            };
            let Term::Lam(domain, proof) = base.as_mut() else {
                panic!("generalized local")
            };
            if mutation == 2 {
                **domain = Term::app(Term::var(4), Term::var(2)); // P(y) instead of P(x).
            } else {
                **proof = Term::var(2); // Capturing original P(y) instead of branch P(x).
            }
        }
        cases.push((cert, false));
    }
    let rows: List<_> = cases.iter().enumerate().map(|(id,(cert,expected))| {
        assert_eq!(cert.verify().is_ok(), *expected);
        assert_eq!(verum_proof::proof_checker_nbe::verify_certificate(cert).is_ok(), *expected);
        serde_json::json!({"id":id.to_string(),"term":cert.term,"claimed_type":cert.claimed_type})
    }).collect();
    let path =
        std::env::temp_dir().join(format!("verum-source-equality-{}.json", std::process::id()));
    std::fs::write(
        &path,
        serde_json::to_vec(&serde_json::json!({"schema_version":1,"certificates":rows})).unwrap(),
    )
    .unwrap();
    let output = std::process::Command::new(replay)
        .arg(&path)
        .output()
        .unwrap();
    std::fs::remove_file(&path).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let verdicts = report["verdicts"].as_array().unwrap();
    assert_eq!(verdicts.len(), cases.len());
    for (id, (verdict, (_, expected))) in verdicts.iter().zip(cases).enumerate() {
        assert_eq!(verdict["id"], id.to_string());
        assert_eq!(verdict["ok"], expected, "{verdict}");
    }
}
