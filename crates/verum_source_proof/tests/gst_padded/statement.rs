//! Reconstruct both implications and all local laws without elaborating the
//! source. A mutation changes one law, length bound or coordinate comparison.
include!("../gst_support/statement.rs");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Variant {
    Original,
    EmptyOffset,
    LostHead,
    LostTail,
    NoLeftBound,
    NoRightBound,
    SkipLast,
    WrongIndex,
}

pub(super) fn expected(variant: Variant) -> Term {
    let mut s = Scope::default();
    bind!(s;
        A:U, L:U, nil:L, cons:(pi x:A,xs:L; L),
        lists:(pi pred:(pi xs:L; U),base:(pred nil),
            step:(pi x:A,xs:L,ih:(pred xs); (pred (cons x xs))),xs:L; (pred xs)),
        N:U, zero:N, succ:(pi i:N; N), le:(pi i:N,j:N; U),
        least:(pi i:N; (le zero i)),
        up:(pi i:N,j:N,h:(le i j); (le (succ i) (succ j))),
        trans:(pi i:N,j:N,k:N,h:(le i j),g:(le j k); (le i k)),
        size:(pi xs:L; N),
        longer:(pi x:A,xs:L; (eq N (size (cons x xs)) (succ (size xs)))),
        O:U,gap:O,present:(pi x:A; O),void:U,
        absurd:(pi t:U,h:void; t),
        disjoint:(pi x:A,h:(eq O (present x) gap); void),
        distinct:(pi x:A,y:A,h:(eq O (present x) (present y)); (eq A x y)),
        at:(pi i:N,xs:L; O),
    );
    s.negative = variant == Variant::EmptyOffset;
    bind!(s; empty:(pi i:N; (eq O (at (control i (succ i)) nil) gap)));
    s.negative = variant == Variant::LostHead;
    bind!(s; first:(pi x:A,xs:L; (eq O (at zero (cons x xs)) (control (present x) gap))));
    s.negative = variant == Variant::LostTail;
    bind!(s;
        later:(pi i:N,x:A,xs:L; (eq O (at (succ i) (cons x xs)) (at (control i (succ i)) xs))),
        width:N, xs:L, ys:L,
    );
    s.negative = variant == Variant::NoLeftBound;
    bind!(s; left:(le (size (control xs ys)) width));
    s.negative = variant == Variant::NoRightBound;
    bind!(s; right:(le (size (control ys xs)) width));
    let columns = |ctx: &Scope| {
        let mut c = ctx.inner();
        c.negative = variant == Variant::SkipLast;
        bind!(c; i:N,inside:(le (succ (control i (succ i))) width));
        c.negative = variant == Variant::WrongIndex;
        let point = t!(c; (eq O (at i xs) (at (control i (succ i)) ys)));
        c.close(point, Term::pi)
    };
    let comparison = t!(s; (iff {columns} (eq L xs ys)));
    s.close(comparison, Term::pi)
}
