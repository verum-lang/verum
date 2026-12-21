//! T5720: Explicit meta-only Pi/Id laws elaborate directly as dependent products
//! without synthesizing a unit argument or extra premise.

use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::{Certificate, Level, Term},
    proof_checker_nbe,
};
use verum_source_proof::{PROFILE, SourceOutcome, SourceReport, SourceRequest, replay};

fn request(source: &str, declaration: &str) -> SourceRequest {
    SourceRequest {
        profile: PROFILE.into(),
        source: source.into(),
        declaration: declaration.into(),
    }
}

fn run_replay(req: &SourceRequest) -> SourceReport {
    replay(&serde_json::to_vec(req).expect("encode source request"))
}

fn check_verified(source: &str, declaration: &str) -> SourceReport {
    let req = request(source, declaration);
    let report = run_replay(&req);
    assert_eq!(
        report.validate_for(&req),
        Ok(SourceOutcome::Verified),
        "expected verified report for {declaration}, got status={} diag={:?}",
        report.status,
        report.diagnostic
    );
    let judgment = report.judgment.as_ref().expect("verified judgment");
    let encoded = serde_json::to_vec(judgment).expect("encode judgment");
    let native = admission::replay(&encoded);
    assert!(native.accepted, "native replay rejected: {native:?}");
    assert_eq!(native.outcome, ReplayOutcome::Accepted);
    judgment
        .certificate
        .verify()
        .expect("substitution checker must accept");
    proof_checker_nbe::verify_certificate(&judgment.certificate)
        .expect("NbE checker must accept");
    report
}

fn check_rejected(source: &str, declaration: &str, label: &str) {
    let req = request(source, declaration);
    let report = run_replay(&req);
    assert_eq!(
        report.status, "rejected",
        "{label}: expected rejected, got status={} diag={:?}",
        report.status, report.diagnostic
    );
    assert!(
        report.judgment.is_none(),
        "{label}: rejected theorem must not emit judgment"
    );
}

fn check_unsupported(source: &str, declaration: &str, label: &str) {
    let req = request(source, declaration);
    let report = run_replay(&req);
    assert_eq!(
        report.status, "unsupported",
        "{label}: expected unsupported, got status={} diag={:?}",
        report.status, report.diagnostic
    );
    assert!(
        report.judgment.is_none(),
        "{label}: unsupported form must not emit judgment"
    );
}

const EVEN_EXACT: &str = r#"
theorem apply_even(
    X: Type,
    Y: Type,
    r: fn(X) -> X,
    w: fn(X) -> Y,
    E: fn(Y, Y) -> Type,
    even: fn<i: meta X>() -> E(w(r(i)), w(i)),
    j: X
): E(w(r(j)), w(j))
proof = even(j);
"#;

const EVEN_REQUIRES_FORALL: &str = r#"
theorem apply_even(
    X: Type,
    Y: Type,
    r: fn(X) -> X,
    w: fn(X) -> Y,
    E: fn(Y, Y) -> Type,
    j: X
)
    requires forall i: X. E(w(r(i)), w(i))
    : E(w(r(j)), w(j))
proof {
    have even: forall i: X. E(w(r(i)), w(i)) by assumption;
    exact(even(j));
}
"#;

#[test]
fn exact_even_hypothesis_and_explicit_call_match_dependent_product_and_native_replay() {
    let report = check_verified(EVEN_EXACT, "apply_even");
    // Exact 7-parameter telescope — no extra premise, no Unit parameter.
    assert_eq!(report.telescope.len(), 7);
    assert_eq!(report.telescope[5].name.as_deref(), Some("even"));

    // Independent de Bruijn oracle for:
    //   X: Type(0), Y: Type(0), r: X -> X, w: X -> Y, E: Y -> Y -> Type(0),
    //   even: Pi(i: X, E(w(r(i)), w(i))), j: X  |-  even(j) : E(w(r(j)), w(j))
    let u0 = Term::universe(0);
    // At index 0: X : U0
    // At index 1: Y : U0
    // At index 2: r : Pi(_: X=var(1), X=var(2))
    let dom_r = Term::pi(Term::var(1), Term::var(2));
    // At index 3: w : Pi(_: X=var(2), Y=var(2))
    let dom_w = Term::pi(Term::var(2), Term::var(2));
    // At index 4: E : Pi(_: Y=var(2), Pi(_: Y=var(3), U0))
    let dom_e = Term::pi(Term::var(2), Term::pi(Term::var(3), u0.clone()));
    // At index 5: even : Pi(i: X=var(4), E(var(1)) (w(var(2)) (r(var(3)) i(var(0)))) (w(var(2)) i(var(0))))
    let dom_even = Term::pi(
        Term::var(4),
        Term::app(
            Term::app(
                Term::var(1),
                Term::app(Term::var(2), Term::app(Term::var(3), Term::var(0))),
            ),
            Term::app(Term::var(2), Term::var(0)),
        ),
    );
    // At index 6: j : X=var(5)
    let dom_j = Term::var(5);
    assert_eq!(report.telescope[5].domain, dom_even);

    // Goal under all 7 binders: E(var(2)) (w(var(3)) (r(var(4)) j(var(0)))) (w(var(3)) j(var(0)))
    let goal = Term::app(
        Term::app(
            Term::var(2),
            Term::app(Term::var(3), Term::app(Term::var(4), Term::var(0))),
        ),
        Term::app(Term::var(3), Term::var(0)),
    );
    // Proof body under all 7 binders: even(var(1)) j(var(0))
    let body = Term::app(Term::var(1), Term::var(0));

    let domains = [u0.clone(), u0, dom_r, dom_w, dom_e, dom_even, dom_j];
    let expected_type = domains
        .iter()
        .rev()
        .fold(goal, |acc, d| Term::pi(d.clone(), acc));
    let expected_term = domains
        .iter()
        .rev()
        .fold(body, |acc, d| Term::lam(d.clone(), acc));

    let judgment = report.judgment.as_ref().unwrap();
    assert_eq!(judgment.certificate.claimed_type, expected_type);
    assert_eq!(judgment.statement, expected_type);
    assert_eq!(judgment.certificate.term, expected_term);

    // Agreement with `requires forall` + `have even by assumption` (same domain for `even`,
    // matching argument order when `even` precedes `j` as a requires premise).
    let req_report = check_verified(EVEN_REQUIRES_FORALL, "apply_even");
    assert_eq!(req_report.telescope.len(), 7);
    // Compare directly against `requires forall` in the exact same binder order (j in goal):
    let even_same_order_param = r#"
theorem apply_even_ordered(
    X: Type,
    Y: Type,
    r: fn(X) -> X,
    w: fn(X) -> Y,
    E: fn(Y, Y) -> Type,
    even: fn<i: meta X>() -> E(w(r(i)), w(i))
): forall j: X. E(w(r(j)), w(j))
proof {
    intro(j);
    exact(even(j));
}
"#;
    let even_same_order_req = r#"
theorem apply_even_ordered(
    X: Type,
    Y: Type,
    r: fn(X) -> X,
    w: fn(X) -> Y,
    E: fn(Y, Y) -> Type
)
    requires forall i: X. E(w(r(i)), w(i))
    : forall j: X. E(w(r(j)), w(j))
proof {
    have even: forall i: X. E(w(r(i)), w(i)) by assumption;
    intro(j);
    exact(even(j));
}
"#;
    let r_param = check_verified(even_same_order_param, "apply_even_ordered");
    let r_req = check_verified(even_same_order_req, "apply_even_ordered");
    assert_eq!(
        r_param.judgment.as_ref().unwrap().certificate.claimed_type,
        r_req.judgment.as_ref().unwrap().certificate.claimed_type,
        "meta-only parameter law must match `requires forall` dependent product identically"
    );

    // Reference stage_obstruction.vr: replacing `requires forall i: index. hom(object_at(i), apex)`
    // + `have leg by assumption` with parameter `leg: fn<i: meta index>() -> hom(object_at(i), apex)`
    // yields the exact same claimed_type.
    let stage_ref = check_verified(
        include_str!("fixtures/stage_obstruction.vr"),
        "cocone_forbids_stage_return",
    );
    let stage_param_src = r#"
public theorem cocone_forbids_stage_return(
    index: Type, obj: Type, hom: fn(obj, obj) -> Type,
    compose: fn<a: meta obj, b: meta obj, c: meta obj>(hom(a,b), hom(b,c)) -> hom(a,c),
    object_at: fn(index) -> obj, next: fn(index) -> index, apex: obj,
    leg: fn<i: meta index>() -> hom(object_at(i), apex)
)
    requires forall i: index. forall r: Type. hom(object_at(next(i)),object_at(i)) implies r
    : forall i: index. forall back: hom(apex,object_at(i)). forall r: Type. r
proof {
    have no_backstep: forall i: index. forall r: Type. hom(object_at(next(i)),object_at(i)) implies r by assumption;
    intro(i,back,r);
    exact(no_backstep(i,r,compose(object_at(next(i)),apex,object_at(i),leg(next(i)),back)));
}
"#;
    let stage_param = check_verified(stage_param_src, "cocone_forbids_stage_return");
    assert_eq!(
        stage_param.judgment.as_ref().unwrap().certificate.claimed_type,
        stage_ref.judgment.as_ref().unwrap().certificate.claimed_type,
        "stage_obstruction parameter law must match requires-forall + have-by-assumption form"
    );

    // Also works in forall binder position, lambda parameter position, and Path rewrite.
    check_verified(
        r#"
theorem in_forall_and_path(
    X: Type,
    Y: Type,
    r: fn(X) -> X,
    w: fn(X) -> Y,
    P: fn(Y) -> Type,
    j: X,
    pj: P(w(j))
): forall even: fn<i: meta X>() -> Path<Y>(w(r(i)), w(i)). P(w(r(j)))
proof {
    intro(even);
    rewrite(even(j));
    exact(pj);
}
"#,
        "in_forall_and_path",
    );
}

#[test]
fn multi_binder_dependent_domain_matches_full_dependent_product() {
    let multi_src = r#"
theorem dep_law(
    X: Type,
    F: fn(X) -> Type,
    Q: fn<a: meta X, b: meta F(a)>() -> Type,
    law: fn<a: meta X, b: meta F(a)>() -> Q(a, b)
): forall x: X. forall y: F(x). Q(x, y)
proof {
    intro(x, y);
    exact(law(x, y));
}
"#;
    let curried_call_src = r#"
theorem dep_law(
    X: Type,
    F: fn(X) -> Type,
    Q: fn<a: meta X, b: meta F(a)>() -> Type,
    law: fn<a: meta X>() -> fn<b: meta F(a)>() -> Q(a, b)
): forall x: X. forall y: F(x). Q(x, y)
proof {
    intro(x, y);
    exact(law(x)(y));
}
"#;
    let req_src = r#"
theorem dep_law(
    X: Type,
    F: fn(X) -> Type,
    Q: fn<a: meta X, b: meta F(a)>() -> Type
)
    requires forall a: X. forall b: F(a). Q(a, b)
    : forall x: X. forall y: F(x). Q(x, y)
proof {
    have law: forall a: X. forall b: F(a). Q(a, b) by assumption;
    intro(x, y);
    exact(law(x, y));
}
"#;
    let r_multi = check_verified(multi_src, "dep_law");
    let r_curried = check_verified(curried_call_src, "dep_law");
    let r_req = check_verified(req_src, "dep_law");

    let t_multi = &r_multi.judgment.as_ref().unwrap().certificate.claimed_type;
    let t_curried = &r_curried.judgment.as_ref().unwrap().certificate.claimed_type;
    let t_req = &r_req.judgment.as_ref().unwrap().certificate.claimed_type;
    assert_eq!(t_multi, t_curried);
    assert_eq!(t_multi, t_req);

    // Universe-polymorphic multi-binder dependent domain.
    let poly = check_verified(
        r#"
theorem poly_dep<universe u, universe v>(
    X: Type(u),
    F: fn(X) -> Type(v),
    Q: fn<a: meta X, b: meta F(a)>() -> Type(max(u, v)),
    law: fn<a: meta X, b: meta F(a)>() -> Q(a, b),
    x: X,
    y: F(x)
): Q(x, y)
proof = law(x, y);
"#,
        "poly_dep",
    );
    assert_eq!(poly.universe_bindings.len(), 2);
    assert!(matches!(
        poly.telescope[0].domain,
        Term::Universe(Level::Var(_))
    ));
}

#[test]
fn alpha_renaming_capture_avoidance_and_nested_argument_substitution() {
    // 1. Alpha renaming yields identical de Bruijn term and claimed_type.
    let orig = check_verified(EVEN_EXACT, "apply_even");
    let renamed = check_verified(
        r#"
theorem apply_even_alpha(
    A: Type,
    B: Type,
    step: fn(A) -> A,
    proj: fn(A) -> B,
    Rel: fn(B, B) -> Type,
    eq_law: fn<k: meta A>() -> Rel(proj(step(k)), proj(k)),
    idx: A
): Rel(proj(step(idx)), proj(idx))
proof = eq_law(idx);
"#,
        "apply_even_alpha",
    );
    assert_eq!(
        orig.judgment.as_ref().unwrap().certificate.claimed_type,
        renamed.judgment.as_ref().unwrap().certificate.claimed_type
    );
    assert_eq!(
        orig.judgment.as_ref().unwrap().certificate.term,
        renamed.judgment.as_ref().unwrap().certificate.term
    );

    // 2. Capture avoidance: outer `i: X` shadowed by `even: fn<i: meta X>() -> ...`
    check_verified(
        r#"
theorem shadow_outer_i(
    X: Type,
    Y: Type,
    r: fn(X) -> X,
    w: fn(X) -> Y,
    E: fn(Y, Y) -> Type,
    i: X,
    even: fn<i: meta X>() -> E(w(r(i)), w(i)),
    j: X
): E(w(r(j)), w(j))
proof = even(j);
"#,
        "shadow_outer_i",
    );
    check_rejected(
        r#"
theorem shadow_outer_i_wrong_goal(
    X: Type,
    Y: Type,
    r: fn(X) -> X,
    w: fn(X) -> Y,
    E: fn(Y, Y) -> Type,
    i: X,
    even: fn<i: meta X>() -> E(w(r(i)), w(i)),
    j: X
): E(w(r(i)), w(i))
proof = even(j);
"#,
        "shadow_outer_i_wrong_goal",
        "even(j) must not unify with outer shadowed i",
    );

    // 3. Capture avoidance: outer `u` referenced inside binder's own domain `fn<u: meta H(u)>() -> P(u)`
    check_verified(
        r#"
theorem domain_shadow_outer_u(
    X: Type,
    H: fn(X) -> Type,
    u: X,
    P: fn(H(u)) -> Type,
    law: fn<u: meta H(u)>() -> P(u),
    h: H(u)
): P(h)
proof = law(h);
"#,
        "domain_shadow_outer_u",
    );

    // 4. Capture avoidance: outer `b: X` substituted past inner binder `b: meta F(a)`
    check_verified(
        r#"
theorem capture_avoiding_second_binder(
    X: Type,
    F: fn(X) -> Type,
    Q: fn<a: meta X, b: meta F(a)>() -> Type,
    b: X,
    y: F(b),
    law: fn<a: meta X, b: meta F(a)>() -> Q(a, b)
): Q(b, y)
proof = law(b, y);
"#,
        "capture_avoiding_second_binder",
    );

    // 5. Nested argument substitution and chaining: `even(r(j))`, `trans(..., even(r(j)), even(j))`
    check_verified(
        r#"
theorem nested_even_chain(
    X: Type,
    Y: Type,
    r: fn(X) -> X,
    w: fn(X) -> Y,
    E: fn(Y, Y) -> Type,
    trans: fn<a: meta Y, b: meta Y, c: meta Y>(E(a, b), E(b, c)) -> E(a, c),
    even: fn<i: meta X>() -> E(w(r(i)), w(i)),
    j: X
): E(w(r(r(j))), w(j))
proof = trans(w(r(r(j))), w(r(j)), w(j), even(r(j)), even(j));
"#,
        "nested_even_chain",
    );

    check_verified(
        r#"
theorem nested_dependent_args(
    X: Type,
    r: fn(X) -> X,
    F: fn(X) -> Type,
    step: fn<a: meta X>(F(a)) -> F(r(a)),
    Q: fn<a: meta X, b: meta F(a)>() -> Type,
    law: fn<a: meta X, b: meta F(a)>() -> Q(a, b),
    x: X,
    y: F(x)
): Q(r(x), step(x, y))
proof = law(r(x), step(x, y));
"#,
        "nested_dependent_args",
    );
}

#[test]
fn mutated_endpoints_domains_indices_scope_escapes_and_corrupted_certificates_are_rejected() {
    // Endpoint mutations
    check_rejected(
        r#"
theorem swapped_goal(
    X: Type, Y: Type, r: fn(X) -> X, w: fn(X) -> Y, E: fn(Y, Y) -> Type,
    even: fn<i: meta X>() -> E(w(r(i)), w(i)), j: X
): E(w(i_bad), w(r(j)))
proof = even(j);
"#,
        "swapped_goal",
        "unbound endpoint",
    );
    check_rejected(
        r#"
theorem swapped_endpoints(
    X: Type, Y: Type, r: fn(X) -> X, w: fn(X) -> Y, E: fn(Y, Y) -> Type,
    even: fn<i: meta X>() -> E(w(r(i)), w(i)), j: X
): E(w(j), w(r(j)))
proof = even(j);
"#,
        "swapped_endpoints",
        "swapped goal endpoints",
    );
    check_rejected(
        r#"
theorem wrong_nesting(
    X: Type, Y: Type, r: fn(X) -> X, w: fn(X) -> Y, E: fn(Y, Y) -> Type,
    even: fn<i: meta X>() -> E(w(r(i)), w(i)), j: X
): E(w(r(r(j))), w(j))
proof = even(j);
"#,
        "wrong_nesting",
        "wrong nesting endpoint",
    );

    // Domain mutations
    check_rejected(
        r#"
theorem wrong_domain_type(
    X: Type, Y: Type, r: fn(X) -> X, w: fn(X) -> Y, E: fn(Y, Y) -> Type,
    even: fn<i: meta Y>() -> E(i, i), j: X
): E(w(r(j)), w(j))
proof = even(j);
"#,
        "wrong_domain_type",
        "wrong binder domain",
    );
    check_rejected(
        r#"
theorem non_type_domain(
    X: Type, Y: Type, r: fn(X) -> X, w: fn(X) -> Y, E: fn(Y, Y) -> Type,
    a: X, even: fn<i: meta a>() -> E(w(r(a)), w(a))
): E(w(r(a)), w(a))
proof = even(a);
"#,
        "non_type_domain",
        "non-type meta domain",
    );
    check_rejected(
        r#"
theorem swapped_dep_binders(
    X: Type, F: fn(X) -> Type,
    Q: fn<a: meta X, b: meta F(a)>() -> Type,
    law: fn<b: meta F(a), a: meta X>() -> Q(a, b),
    x: X, y: F(x)
): Q(x, y)
proof = law(y, x);
"#,
        "swapped_dep_binders",
        "forward reference in dependent domain",
    );

    // Wrong / unbound indices & wrong arity
    check_rejected(
        r#"
theorem wrong_index_value(
    X: Type, Y: Type, r: fn(X) -> X, w: fn(X) -> Y, E: fn(Y, Y) -> Type,
    even: fn<i: meta X>() -> E(w(r(i)), w(i)), j: X, k: X
): E(w(r(j)), w(j))
proof = even(k);
"#,
        "wrong_index_value",
        "wrong index k for goal j",
    );
    check_rejected(
        r#"
theorem wrong_fiber_arg(
    X: Type, F: fn(X) -> Type,
    Q: fn<a: meta X, b: meta F(a)>() -> Type,
    law: fn<a: meta X, b: meta F(a)>() -> Q(a, b),
    x: X, other: X, z: F(other)
): Q(x, z)
proof = law(x, z);
"#,
        "wrong_fiber_arg",
        "wrong dependent fiber",
    );
    check_rejected(
        r#"
theorem unbound_index_call(
    X: Type, Y: Type, r: fn(X) -> X, w: fn(X) -> Y, E: fn(Y, Y) -> Type,
    even: fn<i: meta X>() -> E(w(r(i)), w(i)), j: X
): E(w(r(j)), w(j))
proof = even(missing);
"#,
        "unbound_index_call",
        "unbound index in call",
    );
    check_rejected(
        r#"
theorem over_applied(
    X: Type, Y: Type, r: fn(X) -> X, w: fn(X) -> Y, E: fn(Y, Y) -> Type,
    even: fn<i: meta X>() -> E(w(r(i)), w(i)), j: X
): E(w(r(j)), w(j))
proof = even(j, j);
"#,
        "over_applied",
        "over-applied meta-only law",
    );

    // Scope escapes: binder `i` must not leak to later parameters, goal, or body
    check_rejected(
        r#"
theorem escape_to_param(
    X: Type, Y: Type, r: fn(X) -> X, w: fn(X) -> Y, E: fn(Y, Y) -> Type,
    even: fn<i: meta X>() -> E(w(r(i)), w(i)),
    leaked: E(w(r(i)), w(i))
): E(w(r(i)), w(i))
proof = leaked;
"#,
        "escape_to_param",
        "scope escape to later param",
    );
    check_rejected(
        r#"
theorem escape_to_body(
    X: Type, Y: Type, r: fn(X) -> X, w: fn(X) -> Y, E: fn(Y, Y) -> Type,
    even: fn<i: meta X>() -> E(w(r(i)), w(i)), j: X
): E(w(r(j)), w(j))
proof = even(i);
"#,
        "escape_to_body",
        "scope escape to proof body",
    );
    check_rejected(
        r#"
theorem self_ref_domain(
    F: fn(Type) -> Type,
    P: fn(Type) -> Type,
    law: fn<i: meta F(i)>() -> P(i),
    x: Type
): P(x)
proof = law(x);
"#,
        "self_ref_domain",
        "self-referential domain without outer binder",
    );

    // Mutated native certificates from verified `even(j)` must be rejected by
    // admission::replay, Certificate::verify, and proof_checker_nbe.
    let valid_report = check_verified(EVEN_EXACT, "apply_even");
    let base_judgment = valid_report.judgment.as_ref().unwrap();

    // Mutate proof term: replace innermost `even(j)` (App(Var(1), Var(0))) with unapplied `even` (Var(1))
    let mut bad_term = base_judgment.clone();
    fn replace_innermost_body(t: &Term, replacement: Term) -> Term {
        match t {
            Term::Lam(dom, body) => Term::lam((**dom).clone(), replace_innermost_body(body, replacement)),
            _ => replacement,
        }
    }
    bad_term.certificate = Certificate {
        term: replace_innermost_body(&base_judgment.certificate.term, Term::var(1)),
        claimed_type: base_judgment.certificate.claimed_type.clone(),
        metadata: Default::default(),
    };
    let enc_bad_term = serde_json::to_vec(&bad_term).unwrap();
    let replay_bad = admission::replay(&enc_bad_term);
    assert!(!replay_bad.accepted);
    assert_eq!(replay_bad.outcome, ReplayOutcome::Rejected);
    assert!(bad_term.certificate.verify().is_err());
    assert!(proof_checker_nbe::verify_certificate(&bad_term.certificate).is_err());

    // Mutate proof term to `even(r(j))` while keeping claimed_type `E(w(r(j)), w(j))`
    let mut bad_arg = base_judgment.clone();
    bad_arg.certificate = Certificate {
        term: replace_innermost_body(
            &base_judgment.certificate.term,
            Term::app(Term::var(1), Term::app(Term::var(4), Term::var(0))),
        ),
        claimed_type: base_judgment.certificate.claimed_type.clone(),
        metadata: Default::default(),
    };
    let enc_bad_arg = serde_json::to_vec(&bad_arg).unwrap();
    let replay_bad_arg = admission::replay(&enc_bad_arg);
    assert!(!replay_bad_arg.accepted);
    assert_eq!(replay_bad_arg.outcome, ReplayOutcome::Rejected);
    assert!(bad_arg.certificate.verify().is_err());
    assert!(proof_checker_nbe::verify_certificate(&bad_arg.certificate).is_err());
}

#[test]
fn implicit_constrained_nullary_runtime_and_empty_call_restrictions_preserved() {
    let cases = [
        (
            "implicit meta binder",
            "theorem t(X: Type, Y: Type, E: fn(X, X) -> Type, f: fn<{i: meta X}>() -> E(i, i), j: X): E(j, j) proof = f(j);",
        ),
        (
            "mixed implicit and explicit meta binders",
            "theorem t(X: Type, F: fn(X) -> Type, Q: fn<a: meta X, b: meta F(a)>() -> Type, f: fn<{a: meta X}, b: meta F(a)>() -> Q(a, b), x: X, y: F(x)): Q(x, y) proof = f(x, y);",
        ),
        (
            "refined meta binder",
            "theorem t(X: Type, E: fn(X, X) -> Type, f: fn<i: meta X { true }>() -> E(i, i), j: X): E(j, j) proof = f(j);",
        ),
        (
            "where-constrained rank-2 law",
            "theorem t(X: Type, E: fn(X, X) -> Type, f: fn<i: meta X>() -> E(i, i) where type X: Eq, j: X): E(j, j) proof = f(j);",
        ),
        (
            "unannotated non-meta type param",
            "theorem t(X: Type, f: fn<T>() -> T, x: X): X proof = f(x);",
        ),
        (
            "async meta-only law",
            "theorem t(X: Type, E: fn(X, X) -> Type, f: async fn<i: meta X>() -> E(i, i), j: X): E(j, j) proof = f(j);",
        ),
        (
            "extern meta-only law",
            "theorem t(X: Type, E: fn(X, X) -> Type, f: extern \"C\" fn<i: meta X>() -> E(i, i), j: X): E(j, j) proof = f(j);",
        ),
        (
            "context-bearing meta-only law",
            "theorem t(X: Type, E: fn(X, X) -> Type, f: fn<i: meta X>() -> E(i, i) using [Ctx], j: X): E(j, j) proof = f(j);",
        ),
        (
            "pure modifier on meta-only law",
            "theorem t(X: Type, E: fn(X, X) -> Type, f: pure fn<i: meta X>() -> E(i, i), j: X): E(j, j) proof = f(j);",
        ),
        (
            "omitted return type (Unit)",
            "theorem t(X: Type, f: fn<i: meta X>(), j: X): X proof = j;",
        ),
        (
            "nullary runtime fn()",
            "theorem t(X: Type, f: fn() -> X): X proof = f();",
        ),
        (
            "empty call even()",
            "theorem t(X: Type, E: fn(X, X) -> Type, even: fn<i: meta X>() -> E(i, i), j: X): E(j, j) proof = even();",
        ),
        (
            "explicit generic-bracket call even<j>()",
            "theorem t(X: Type, E: fn(X, X) -> Type, even: fn<i: meta X>() -> E(i, i), j: X): E(j, j) proof = even<j>();",
        ),
        (
            "empty dependent type application F()",
            "theorem t(X: Type, F: fn(X) -> Type, x: F()): F() proof = x;",
        ),
    ];

    for (label, src) in cases {
        check_unsupported(src, "t", label);
    }
}
