//! Rebuild the complete scanner contract in the native checker.
//! No binder or subterm is taken from the source report.
include!("../gst_support/statement.rs");

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Variant {
    Original,
    IgnoreHit,
    StopOnMiss,
    ReverseOrder,
    Maximum,
    Coverage,
    Empty,
    Fallback,
}

pub(super) fn expected(variant: Variant) -> Term {
    let mut s = Scope::default();
    bind!(s;
        O:U, L:U, nil:L, cons:(pi x:O,xs:L; L),
        lists:(pi pred:(pi xs:L; U),base:(pred nil),
            step:(pi x:O,xs:L,ih:(pred xs); (pred (cons x xs))),xs:L; (pred xs)),
        I:U, lt:(pi i:I,j:I; U), slot:(pi x:O,i:I; U), kept:(pi i:I; U),
        void:U, absurd:(pi t:U,z:void; t),
        mem:(pi xs:L,o:O; U),
        empty:(pi o:O,m:(mem nil o); void),
        split:(pi x:O,xs:L,o:O,t:U,m:(mem (cons x xs) o),
            h:(pi e:(eq O o x); t),r:(pi m:(mem xs o); t); t),
        sorted:(pi xs:L; U),
        suffix:(pi x:O,xs:L,s:(sorted (cons x xs)); (sorted xs)),
    );
    s.negative = variant == Variant::ReverseOrder;
    bind!(s;
        before:(pi x:O,xs:L,o:O,i:I,j:I,s:(sorted (cons x xs)),m:(mem xs o),
            h:(slot x i),g:(slot o j); (control (lt i j) (lt j i))),
        fallback:O, scan:(pi xs:L; O), base:(eq O (scan nil) fallback),
    );
    s.negative = variant == Variant::IgnoreHit;
    bind!(s;
        hit:(pi x:O,xs:L,i:I,h:(slot x i),k:(kept i);
            (eq O (scan (cons x xs)) (control x (scan xs)))),
    );
    s.negative = variant == Variant::StopOnMiss;
    bind!(s;
        skip:(pi x:O,xs:L,z:(pi i:I,h:(slot x i),k:(kept i); void);
            (eq O (scan (cons x xs)) (control (scan xs) x))),
        decide:(pi x:O,t:U,yes:(pi i:I,h:(slot x i),k:(kept i); t),
            no:(pi z:(pi i:I,h:(slot x i),k:(kept i); void); t); t),
        a:O,
        cover:(pi i:I,k:(kept i); (sigma o:O; (slot o i))),
        pick:(pi w:(sigma o:O,i:I,t:(slot o i); (kept i)); (sigma i:I,t:(slot a i); (kept i))),
    );
    s.negative = variant == Variant::Empty;
    bind!(s;
        otherwise:(pi z:(pi i:I,k:(kept i); void); (eq O a (control fallback a))),
    );
    s.negative = variant == Variant::Maximum;
    bind!(s;
        minimum:(pi i:I,k:(kept i),h:(slot a i),j:I,p:(kept j),e:(control (lt j i) (lt i j)); void),
        ys:L,s:(sorted ys),
    );
    s.negative = variant == Variant::Coverage;
    bind!(s;
        included:(pi o:O,i:I,h:(slot o i),k:(kept i); (mem ys (control o a))),
    );
    s.negative = variant == Variant::Fallback;
    let body = t!(s; (eq O (scan ys) (control a fallback)));
    s.close(body, Term::pi)
}
