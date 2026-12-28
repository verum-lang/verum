//! The chosen index must be the one computed by the supplied scan.
//! Both the position test and the survival test refer to that same index.
use super::first;
include!("../gst_support/statement.rs");

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Variant {
    Original,
    Reverse,
    IgnoreHead,
    OrderEmpty,
    CoverEmpty,
    PickFallback,
    TestFallback,
}

// Share the independently constructed prefix, up to and including coverage
// of the retained IDs. No domain or name comes from module elaboration.
fn retained() -> Scope {
    let mut s = Scope::default();
    let mut ty = first::expected(first::Variant::Original);
    for name in [
        "I", "L", "nil", "cons", "lists", "next", "le", "rise", "trans", "ordered", "bound",
        "suffix", "mem", "void", "absurd", "empty", "head", "split", "no_back", "O", "fallback",
        "slot", "single", "ids", "order", "cover",
    ] {
        let Term::Pi(domain, rest) = ty else {
            panic!("missing first_retained domain {name}");
        };
        s.names.push(name);
        s.domains.push(*domain);
        ty = *rest;
    }
    assert!(matches!(ty, Term::Sigma(..)));
    s
}

pub(super) fn expected(variant: Variant) -> Term {
    let mut s = retained();
    s.negative = variant == Variant::Reverse;
    bind!(s;
        ol:U, end:ol, push:(pi x:O,xs:ol; ol),
        positions:(pi pred:(pi xs:ol; U),base:(pred end),
            step:(pi x:O,xs:ol,ih:(pred xs); (pred (push x xs))),xs:ol; (pred xs)),
        at:(pi xs:ol,o:O; U),
        absent:(pi o:O,m:(at end o); void),
        unpack:(pi x:O,xs:ol,o:O,t:U,m:(at (push x xs) o),
            h:(pi e:(eq O o x); t),r:(pi m:(at xs o); t); t),
        sorted:(pi xs:ol; U),
        tail:(pi x:O,xs:ol,s:(sorted (push x xs)); (sorted xs)),
        before:(pi x:O,xs:ol,o:O,i:I,j:I,s:(sorted (push x xs)),m:(at xs o),
            h:(slot x i),g:(slot o j); (control (le (next i) j) (le (next j) i))),
    );
    s.negative = variant == Variant::IgnoreHead;
    bind!(s;
        scan:(pi xs:ol; O), base:(eq O (scan end) fallback),
        hit:(pi x:O,xs:ol,i:I,h:(slot x i),k:(mem ids i);
            (eq O (scan (push x xs)) (control x fallback))),
        skip:(pi x:O,xs:ol,z:(pi i:I,h:(slot x i),k:(mem ids i); void);
            (eq O (scan (push x xs)) (scan xs))),
        decide:(pi x:O,t:U,yes:(pi i:I,h:(slot x i),k:(mem ids i); t),
            no:(pi z:(pi i:I,h:(slot x i),k:(mem ids i); void); t); t),
    );
    s.negative = variant == Variant::OrderEmpty;
    bind!(s; ys:ol,r:(sorted (control ys end)));
    s.negative = variant == Variant::CoverEmpty;
    bind!(s;
        included:(pi o:O,i:I,h:(slot o i),k:(mem ids i); (at (control ys end) o)),
        survives:(pi o:O; U),
    );
    let pick = |ctx: &Scope| {
        if variant == Variant::PickFallback {
            t!(ctx; fallback)
        } else {
            t!(ctx; (scan ys))
        }
    };
    s.negative = variant == Variant::TestFallback;
    let body = t!(s; (both
        (pi w:(sigma o:O,i:I,t:(slot o i); (mem ids i)); (sigma i:I,t:(slot {pick} i); (mem ids i)))
        (pi same:(pi p:O; (iff (sigma i:I,t:(slot p i); (mem ids i)) (survives p)));
            (iff (sigma p:O; (survives p)) (survives (control (scan ys) fallback))))));
    s.close(body, Term::pi)
}
