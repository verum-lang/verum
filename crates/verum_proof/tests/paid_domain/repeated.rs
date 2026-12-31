//! Child test module of the paid_domain integration test.
use super::{
    Candidate, Failure, Outcome, ROW, Registration, S, SUPPORT, Span, candidate, freeze, record,
    registration,
};

const FACT: &str = "Kira Sol ships. Sol! SOL? Sol. Later? Sol.";
const DOC: &str = "Kira Sol ships. Sol! SOL? Sol. Later? Sol. Who ships?Wait. SOL.";
const SITES: [Candidate<'static>; 3] = [ROW[0], ROW[1], candidate(16, 19, S)];

#[test]
fn repeated_copies_before_and_after_the_first_question_do_not_change_the_reply_site() {
    let r = registration(FACT, 21, &SITES);
    let (a, e) = record(r, DOC, S);
    assert_eq!(a.observation, Some(Span { start: 59, end: 62 }));
    let expected = Ok(Outcome::Measured {
        candidates: 0b110,
        survivors: 0b01,
    });
    assert_eq!(freeze(r).unwrap().classify(a, e), expected);
    // An independent witness may establish either or both eligible copies.
    // This does not prove that a particular learned rule chose that witness.
    let both = [SITES[1].address, SITES[2].address];
    for sites in [&both[..], &both[1..]] {
        let mut support = SUPPORT;
        support[0].sites = sites;
        let trial = Registration {
            support: &support,
            ..r
        };
        assert_eq!(freeze(trial).unwrap().classify(a, e), expected);
    }
}

#[test]
fn equal_words_cannot_move_across_a_cut_or_be_repeated_in_a_witness() {
    let r = registration(FACT, 21, &SITES);
    for start in [21, 26, 38] {
        let invalid = candidate(start, start + 3, S);
        assert!(FACT[start..start + 3].eq_ignore_ascii_case("sol"));
        let shifted = [ROW[0], ROW[1], invalid];
        let trial = Registration {
            copies: &shifted,
            ..r
        };
        assert!(matches!(freeze(trial), Err(Failure::Inventory)));
        let mut support = SUPPORT;
        let addresses = [invalid.address];
        support[0].sites = &addresses;
        let trial = Registration {
            support: &support,
            ..r
        };
        assert!(matches!(freeze(trial), Err(Failure::Support(0))));
    }
    for sites in [
        [SITES[1].address, SITES[1].address],
        [SITES[2].address, SITES[1].address],
    ] {
        let mut support = SUPPORT;
        support[0].sites = &sites;
        let trial = Registration {
            support: &support,
            ..r
        };
        assert!(matches!(freeze(trial), Err(Failure::Support(0))));
    }
    let collapsed = [SITES[0], SITES[1]];
    assert!(matches!(
        freeze(registration(FACT, 21, &collapsed)),
        Err(Failure::Inventory)
    ));
    assert!(matches!(
        freeze(registration(FACT, 31, &SITES)),
        Err(Failure::Boundary)
    ));
}

#[test]
fn no_implicit_selection_among_competing_reply_sites_or_across_a_question() {
    for before in [
        "Wait. SOL. ",
        "Wait. SoL ",
        "Wait. SOL? ",
        "Wait. SOL. Next? ",
    ] {
        let mut r = registration(FACT, 21, &SITES);
        r.expected.before = before;
        assert!(matches!(freeze(r), Err(Failure::Unsupported)));
    }
    // GST's lexical observer can ignore case in a literal. This exact
    // externally pinned frame deliberately refuses to substitute the bytes.
    let r = registration(FACT, 21, &SITES);
    let frozen = freeze(r).unwrap();
    let mut other = r;
    other.expected.before = "wait. ";
    let (a, e) = record(
        other,
        "Kira Sol ships. Sol! SOL? Sol. Later? Sol. Who ships?wait. SOL.",
        S,
    );
    assert_eq!(frozen.classify(a, e), Err(Failure::Frame));
}
