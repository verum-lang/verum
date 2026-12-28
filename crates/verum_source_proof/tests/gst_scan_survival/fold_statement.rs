//! Full native types for the fold law and its application. Both use the
//! same update rules. In the second, retention is membership of the given
//! ordered ID list, not an extra predicate supplied by the caller.
include!("../gst_support/statement.rs");

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Mutation {
    Original,
    Overwrite,
    NoWrite,
    MarkLost,
    MissWrites,
    ReverseFold,
    Reset,
}

fn updates(mut s: Scope, mutation: Mutation, integrated: bool) -> Scope {
    let retained = |ctx: &Scope| {
        if integrated {
            t!(ctx; (mem ids i))
        } else {
            t!(ctx; (kept i))
        }
    };
    s.negative = mutation == Mutation::NoWrite;
    bind!(s;
        decide:(pi x:O,t:U,yes:(pi i:I,h:(slot x i),k:{retained}; t),
            no:(pi z:(pi i:I,h:(slot x i),k:{retained}; void); t); t),
        state:U, vacant:state, taken:(pi x:O; state), insert:(pi a:state,x:O; state),
        fill:(pi x:O; (eq state (insert vacant x) (control (taken x) vacant))),
    );
    s.negative = mutation == Mutation::Overwrite;
    bind!(s;
        keep:(pi p:O,x:O; (eq state (insert (taken p) x) (taken (control p x)))),
        update:(pi a:state,x:O; state),
    );
    s.negative = mutation == Mutation::MarkLost;
    bind!(s;
        mark:(pi a:state,x:O,i:I,h:(slot x i),k:{retained};
            (eq state (update a x) (control (insert a x) a))),
    );
    s.negative = mutation == Mutation::MissWrites;
    bind!(s;
        miss:(pi a:state,x:O,z:(pi i:I,h:(slot x i),k:{retained}; void);
            (eq state (update a x) (control a (insert a x)))),
        fold:(pi xs:ol,a:state; state),
        done:(pi a:state; (eq state (fold end a) a)),
    );
    let next = |ctx: &Scope| match mutation {
        Mutation::ReverseFold => t!(ctx; (update (fold xs a) x)),
        Mutation::Reset => t!(ctx; (fold xs (update vacant x))),
        _ => t!(ctx; (fold xs (update a x))),
    };
    bind!(s;
        step:(pi x:O,xs:ol,a:state; (eq state (fold (push x xs) a) {next})),
    );
    if !integrated {
        bind!(s; fallback:O);
    }
    bind!(s;
        finish:(pi a:state; O),
        defaulted:(eq O (finish vacant) fallback),
        found:(pi p:O; (eq O (finish (taken p)) p)),
    );
    s
}

pub(super) fn scan(mutation: Mutation) -> Term {
    let mut s = Scope::default();
    bind!(s;
        O:U, ol:U, end:ol, push:(pi x:O,xs:ol; ol),
        positions:(pi pred:(pi xs:ol; U),base:(pred end),
            step:(pi x:O,xs:ol,ih:(pred xs); (pred (push x xs))),xs:ol; (pred xs)),
        I:U,slot:(pi x:O,i:I; U),kept:(pi i:I; U),void:U,
    );
    let s = updates(s, mutation, false);
    let body = t!(s; (both
        (pi xs:ol,p:O; (eq state (fold xs (taken p)) (taken p)))
        (both (eq O (finish (fold end vacant)) fallback)
            (both
                (pi x:O,xs:ol,i:I,h:(slot x i),k:(kept i); (eq O (finish (fold (push x xs) vacant)) x))
                (pi x:O,xs:ol,z:(pi i:I,h:(slot x i),k:(kept i); void);
                    (eq O (finish (fold (push x xs) vacant)) (finish (fold xs vacant))))))));
    s.close(body, Term::pi)
}

pub(super) fn combined(mutation: Mutation) -> Term {
    // These independently checked domains are the two list interfaces and
    // coverage/order hypotheses of scan_survival. Replace its scanner and
    // three equations by the local state transition and its fold.
    let mut s = Scope::default();
    let mut ty = super::statement::expected(super::statement::Variant::Original);
    for name in [
        "I",
        "L",
        "nil",
        "cons",
        "lists",
        "next",
        "le",
        "rise",
        "trans",
        "ordered",
        "bound",
        "suffix",
        "mem",
        "void",
        "absurd",
        "empty",
        "head",
        "split",
        "no_back",
        "O",
        "fallback",
        "slot",
        "single",
        "ids",
        "order",
        "cover",
        "ol",
        "end",
        "push",
        "positions",
        "at",
        "absent",
        "unpack",
        "sorted",
        "tail",
        "before",
    ] {
        let Term::Pi(domain, rest) = ty else {
            panic!("missing scan_survival domain {name}");
        };
        s.names.push(name);
        s.domains.push(*domain);
        ty = *rest;
    }
    let mut s = updates(s, mutation, true);
    bind!(s;
        ys:ol,r:(sorted ys),
        included:(pi o:O,i:I,h:(slot o i),k:(mem ids i); (at ys o)),
        survives:(pi o:O; U),
    );
    let body = t!(s; (both
        (pi w:(sigma o:O,i:I,t:(slot o i); (mem ids i));
            (sigma i:I,t:(slot (finish (fold ys vacant)) i); (mem ids i)))
        (pi same:(pi p:O; (iff (sigma i:I,t:(slot p i); (mem ids i)) (survives p)));
            (iff (sigma p:O; (survives p)) (survives (finish (fold ys vacant)))))));
    s.close(body, Term::pi)
}
