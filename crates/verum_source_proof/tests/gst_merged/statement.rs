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

pub(super) fn covered_iff(negative: bool) -> Term {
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
    let goal = covered(&s);
    s.close(goal, Term::pi)
}
