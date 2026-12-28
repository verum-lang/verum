//! Independent native types for the bridge and for its composition. The
//! only operations shared with source generation are the proof calculus
//! and its binder convention.
include!("../gst_support/statement.rs");

fn inputs(s: &mut Scope) {
    bind!(s;
        C:U, I:U, O:U, key:(pi p:C; I),
        candidate:(pi p:C; U), compatible:(pi p:C; U), retained:(pi i:I; U),
        agrees:(pi p:C; U), slot:(pi o:O,i:I; U),
        unique:(pi p:C,q:C,m:(candidate p),n:(candidate q),e:(eq I (key p) (key q)); (eq C p q)),
        single:(pi o:O,i:I,j:I,h:(slot o i),k:(slot o j); (eq I i j)),
    );
}

fn coverage(s: &mut Scope) {
    bind!(s;
        candidates:(pi p:C,m:(candidate p); (sigma o:O; (slot o (key p)))),
        ids:(pi i:I,m:(retained i); (sigma o:O; (slot o i))),
    );
}

fn kept(s: &Scope) -> Term {
    t!(s;(sigma i:I,h:(slot o i); (retained i)))
}

fn survives(s: &Scope) -> Term {
    t!(s;(sigma p:C,m:(candidate p),h:(slot o (key p)); (compatible p)))
}

fn full(s: &Scope) -> Term {
    t!(s;(sigma p:C,m:(candidate p),h:(slot o (key p)); (agrees p)))
}

fn exact(s: &Scope) -> Term {
    t!(s;(both
        (pi p:C,m:(candidate p); (iff
            (sigma i:I,k:(retained i); (eq I i (key p))) (compatible p)))
        (pi i:I,k:(retained i); (sigma q:C,m:(candidate q); (eq I (key q) i)))))
}

fn some(s: &Scope) -> Term {
    t!(s;(sigma p:C,m:(candidate p); (compatible p)))
}

fn all(s: &Scope) -> Term {
    t!(s;(pi p:C,m:(candidate p),f:(compatible p); (agrees p)))
}

// A requirement to retain a surviving row cannot replace full output
// agreement. For example two compatible owners may differ off the view.
fn bridge(s: &Scope) -> Term {
    t!(s;(both
        (iff (pi o:O; (iff {kept} {survives})) {exact})
        (both
            (iff (sigma o:O; {survives}) {some})
            (iff (pi o:O,h:{survives}; (control {full} {kept})) {all}))))
}

fn row(s: &Scope) -> Term {
    t!(s;(both (iff {kept} {survives})
        (pi d:(eq B active yes); (both (eq B seen yes)
            (both (eq B field_only no)
                (both (pi e:(eq O o anchor); {survives})
                      (pi f:{survives}; {full})))))))
}

fn valid(s: &Scope) -> Term {
    t!(s;(both {exact}
        (both
            (pi d:(eq B active yes); (both (eq B seen yes) (both {some} {all})))
            (pi h:(eq B field_only yes); (eq B active no)))))
}

// A failure of presence/compatibility alone is not a refutation of a
// global event. A filtered-out candidate can belong to a valid event.
fn covered(s: &Scope) -> Term {
    t!(s;(both
        (iff (pi j:J,k:(K j); ((lam o:O; {row}) (owner j k))) {valid})
        (pi j:J,k:(K j),negative:(pi bad:((lam o:O; (control {row} {survives})) (owner j k)); void),
            event:{valid}; void)))
}

pub(super) fn merged_iff(negative: bool) -> Term {
    let mut s = Scope {
        negative,
        ..Default::default()
    };
    inputs(&mut s);
    coverage(&mut s);
    let goal = bridge(&s);
    s.close(goal, Term::pi)
}

fn covered_inputs(negative: bool) -> Scope {
    let mut s = Scope {
        negative,
        ..Default::default()
    };
    inputs(&mut s);
    bind!(s;
        anchor:O, B:U, yes:B, no:B, void:U,
        absurd:(pi t:U,e:void; t),
        clash:(pi e:(eq B no yes); void),
        bits:(pi x:B,t:U,f:(pi h:(eq B x yes); t),g:(pi h:(eq B x no); t); t),
        seen:B, active:B, field_only:B, J:U, K:(pi j:J; U),
        owner:(pi j:J,k:(K j); O),
    );
    coverage(&mut s);
    bind!(s;
        pick:(pi h:(sigma o:O; {kept}); ((lam o:O; {kept}) anchor)),
        cover:(pi o:O; (sigma j:J,k:(K j); (eq O (owner j k) o))),
    );
    s
}

pub(super) fn covered_iff(negative: bool) -> Term {
    let s = covered_inputs(negative);
    let goal = covered(&s);
    s.close(goal, Term::pi)
}

fn selector(s: &mut Scope) {
    bind!(s;
        sel:(pi b:B,x:B,y:B; B),
        on:(pi x:B,y:B; (eq B (sel yes x y) x)),
        off:(pi x:B,y:B; (eq B (sel no x y) y)),
    );
}

// Reconstruct the exact left-associated decision tree, including both
// postcondition guards. Keeping the guards matters for abstract selectors
// whose equations hold propositionally rather than by computation.
fn post(s: &Scope, live: Term, compared: Term) -> Term {
    let choose = |b, x, y| Term::app(Term::app(Term::app(s.var("sel"), b), x), y);
    let neg = |b| choose(b, s.var("no"), s.var("yes"));
    let and = |x, y| choose(x, y, s.var("no"));
    let implies = |x, y| choose(neg(x), s.var("yes"), y);
    let exact = choose(s.var("kept"), compared.clone(), neg(compared));
    let decision = and(
        and(
            and(s.var("seen"), neg(s.var("field_only"))),
            implies(s.var("required"), live.clone()),
        ),
        implies(live, s.var("full")),
    );
    let result = and(exact, implies(s.var("active"), decision));
    choose(s.var("yes"), and(s.var("yes"), result), s.var("yes"))
}

fn row_post(s: &Scope) -> Term {
    // Comparing retained membership to the anchor flag would invalidate
    // a correct event with more than one surviving owner.
    post(s, s.var("live"), t!(s; (control live required)))
}

pub(super) fn false_row(negative: bool) -> Term {
    let mut s = Scope {
        negative,
        ..Default::default()
    };
    bind!(s;
        B:U, yes:B, no:B, void:U,
        absurd:(pi t:U,e:void; t),
        clash:(pi e:(eq B no yes); void),
        bits:(pi x:B,t:U,f:(pi h:(eq B x yes); t),g:(pi h:(eq B x no); t); t),
    );
    selector(&mut s);
    bind!(s;
        Kept:U, Survives:U, Required:U, Agrees:U,
        kept:B, live:B, required:B, full:B, seen:B, active:B, field_only:B,
        read_k:(pi h:(eq B kept yes); Kept),
        make_k:(pi h:Kept; (eq B kept yes)),
        read_s:(pi h:(eq B live yes); Survives),
        make_s:(pi h:Survives; (eq B live yes)),
        required_if:(pi h:(eq B required yes); Required),
        full_if:(pi d:(eq B active yes),f:Survives,g:Agrees; (eq B full yes)),
    );
    let goal = t!(s;(pi failed:(eq B {row_post} no),
        r:(both (iff Kept Survives)
            (pi d:(eq B active yes); (both (eq B seen yes)
                (both (eq B field_only no)
                    (both (pi p:Required; Survives)
                          (pi q:Survives; Agrees)))))); void));
    s.close(goal, Term::pi)
}

fn live(s: &Scope) -> Term {
    t!(s;(sel present (sel (sel seen no yes) yes matched) no))
}

fn event_post(s: &Scope) -> Term {
    post(s, live(s), live(s))
}

pub(super) fn failed_event(negative: bool) -> Term {
    let mut s = covered_inputs(negative);
    bind!(s; j:J, k:(K j));
    selector(&mut s);
    bind!(s;
        kept:B, present:B, matched:B, required:B, full:B,
        read_k:(pi h:(eq B kept yes); ((lam o:O; {kept}) (owner j k))),
        make_k:(pi h:((lam o:O; {kept}) (owner j k)); (eq B kept yes)),
        read_s:(pi h:(eq B {live} yes); ((lam o:O; {survives}) (owner j k))),
        make_s:(pi h:((lam o:O; {survives}) (owner j k)); (eq B {live} yes)),
        required_if:(pi h:(eq B required yes); (eq O (owner j k) anchor)),
        full_if:(pi d:(eq B active yes),
            f:((lam o:O; {survives}) (owner j k)),
            g:((lam o:O; {full}) (owner j k)); (eq B full yes)),
    );
    // A non-surviving owner may simply be absent from both lists.
    let goal = t!(s;(pi failed:(eq B (control {event_post} {live}) no),
                        event:{valid}; void));
    s.close(goal, Term::pi)
}
