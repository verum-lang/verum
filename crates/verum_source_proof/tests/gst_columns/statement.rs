//! First use the independently constructed output and coordinate domains,
//! then quantify over a separate cell carrier for each position.
use super::padded;
include!("../gst_support/statement.rs");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Variant {
    Original,
    OtherDictionary,
    MissingRowAtom,
    MissingTargetAtom,
    SwapRow,
    SwapTarget,
    NoCandidate,
    NoDecision,
    SkipLast,
}

pub(super) fn expected(variant: Variant) -> Term {
    let mut s = Scope::default();
    let mut ty = padded::expected(padded::Variant::Original);
    for name in [
        "A", "L", "nil", "cons", "lists", "N", "zero", "succ", "le", "least", "up", "trans",
        "size", "longer", "O", "gap", "present", "void", "absurd", "disjoint", "distinct", "at",
        "empty", "first", "later",
    ] {
        let Term::Pi(domain, rest) = ty else {
            panic!("missing padded_iff domain {name}");
        };
        s.names.push(name);
        s.domains.push(*domain);
        ty = *rest;
    }
    s.negative = variant == Variant::OtherDictionary;
    bind!(s;
        cell:(pi i:N; U), known:(pi i:N,a:O; U),
        encode:(pi i:N,a:O; (cell i)), decode:(pi i:N,c:(cell i); O),
        inverse:(pi i:N,a:O,h:(known (control i (succ i)) a);
            (eq O (decode i (encode i a)) a)),
        width:N, xs:L, ys:L, active:U, candidate:U,
        left:(pi d:active,c:candidate; (le (size xs) width)),
        right:(pi d:active; (le (size ys) width)),
        row:(pi i:N; (cell i)), target:(pi i:N; (cell i)),
    );
    s.negative = variant == Variant::MissingRowAtom;
    bind!(s; stored:(pi i:N,d:active,c:candidate,u:(le (succ i) width);
        (known i (at i (control xs ys)))));
    s.negative = variant == Variant::MissingTargetAtom;
    bind!(s; proposed:(pi i:N,d:active,u:(le (succ i) width);
        (known i (at i (control ys xs)))));
    s.negative = variant == Variant::SwapRow;
    bind!(s; read:(pi i:N,d:active,c:candidate,u:(le (succ i) width);
        (eq (cell i) (row i) (encode i (at i (control xs ys))))));
    s.negative = variant == Variant::SwapTarget;
    bind!(s; choice:(pi i:N,d:active,u:(le (succ i) width);
        (eq (cell i) (target i) (encode i (at i (control ys xs))))));
    s.negative = variant == Variant::NoDecision;
    bind!(s; d:(control active candidate));
    s.negative = variant == Variant::NoCandidate;
    bind!(s; c:(control candidate active));
    s.negative = variant == Variant::SkipLast;
    let law = t!(s; (iff
        (pi i:N,u:(le (succ (control i (succ i))) width); (eq (cell i) (row i) (target i)))
        (eq L xs ys)));
    s.close(law, Term::pi)
}
