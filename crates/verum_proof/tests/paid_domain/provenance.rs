//! Include as a child module of tests/paid_domain.rs to reuse the public
//! paid-suffix record builder. The declaration fixture is separate from evidence.
use super::{K, Outcome, S, Span, candidate, record, registration};
use verum_proof::{
    paid_domain::{self, Registration, Support},
    paid_prior::Prediction,
    paid_provenance::{Failure, Plan, Program, verify},
    paid_readers::Candidate,
};

const FACT: &str = "Kira Sol ships. Sol!";
const DOC: &str = "Kira Sol ships. Sol! Who ships?Wait. SOL.";
const L: &str = r#"["leo"]"#;
const FIRST: Span = Span { start: 5, end: 8 };
const SECOND: Span = Span { start: 16, end: 19 };
const KIRA: Span = Span { start: 0, end: 4 };
const COPIES: [Candidate<'static>; 3] =
    [candidate(0, 4, K), candidate(5, 8, S), candidate(16, 19, S)];
const REL: &str = r#"{"pivot":0,"offset":-1,"width":1,"via":null}"#;
const EDGE: &str = r#"{"pivot":0,"offset":0,"width":1,"via":null,"edge":0}"#;
const CUE: &str = r#"["?","who",1]"#;
const FORECAST: [Prediction<'static>; 2] = [
    Prediction {
        id: "[0,0,0]",
        signal: S,
    },
    Prediction {
        id: "[0,1,0]",
        signal: K,
    },
];
const PROGRAMS: [Program<'static>; 2] = [
    Program {
        id: FORECAST[0].id,
        cue: CUE,
        rule_json: REL,
    },
    Program {
        id: FORECAST[1].id,
        cue: CUE,
        rule_json: EDGE,
    },
];
const SUPPORT: [Support<'static>; 2] = [
    Support {
        id: FORECAST[0].id,
        sites: &[FIRST],
    },
    Support {
        id: FORECAST[1].id,
        sites: &[KIRA],
    },
];

fn approved<'a>(fact: &'a str, copies: &'a [Candidate<'a>]) -> Plan<'a> {
    let setup = registration(fact, fact.len(), copies);
    Plan {
        context: setup.context,
        prefix_end: setup.prefix_end,
        expected: setup.expected,
        copies,
        predictions: &FORECAST,
        programs: &PROGRAMS,
    }
}

#[test]
fn repeated_signal_does_not_authorize_moving_a_forecast_to_another_row() {
    let plan = approved(FACT, &COPIES);
    let checked = verify(plan, &SUPPORT).unwrap();
    let setup = registration(FACT, FACT.len(), &COPIES);
    let (a, e) = record(setup, DOC, S);
    assert_eq!(a.observation, Some(Span { start: 37, end: 40 }));
    assert_eq!(
        checked.classify(a, e),
        Ok(Outcome::Measured {
            candidates: 6,
            survivors: 1
        })
    );
    for sites in [&[SECOND][..], &[FIRST, SECOND][..]] {
        let mut other = SUPPORT;
        other[0].sites = sites;
        // Both are copies at the right address and carry the right signal.
        let merely_eligible = Registration {
            predictions: &FORECAST,
            support: &other,
            ..setup
        };
        assert!(paid_domain::freeze(merely_eligible).is_ok());
        assert!(matches!(verify(plan, &other), Err(Failure::Source(0))));
    }
}

#[test]
fn withdrawing_only_the_reachable_site_keeps_a_measurable_refutation() {
    let mut copies = COPIES;
    copies[1].signal = L;
    let fact = "Kira Leo ships. Sol!";
    let mut predictions = FORECAST;
    predictions[0].signal = L;
    let plan = Plan {
        predictions: &predictions,
        ..approved(fact, &copies)
    };
    let checked = verify(plan, &SUPPORT).unwrap();
    let (a, e) = record(
        registration(fact, fact.len(), &copies),
        "Kira Leo ships. Sol! Who ships?Wait. SOL.",
        S,
    );
    assert_eq!(
        checked.classify(a, e),
        Ok(Outcome::Measured {
            candidates: 4,
            survivors: 0
        })
    );

    let mut stale = SUPPORT;
    stale[0].sites = &[SECOND];
    let unchanged = Plan {
        predictions: &FORECAST,
        ..plan
    };
    assert!(matches!(verify(unchanged, &stale), Err(Failure::Source(0))));
}

#[test]
fn every_anchor_must_be_covered_and_its_site_listed_before_the_question() {
    let mut p = approved("Kira Sol ships. Sol ships! Sol? Sol ships.", &COPIES);
    p.prefix_end = 27;
    p.programs = &PROGRAMS[..1];
    p.predictions = &FORECAST[..1];
    let both = [Support {
        id: FORECAST[0].id,
        sites: &[FIRST, SECOND],
    }];
    assert!(verify(p, &both).is_ok());
    assert!(matches!(
        verify(p, &SUPPORT[..1]),
        Err(Failure::Incomplete(0))
    ));

    let mut p = approved("Kira Sol ships. ships!", &COPIES[..2]);
    p.programs = &PROGRAMS[..1];
    p.predictions = &FORECAST[..1];
    assert!(matches!(
        verify(p, &SUPPORT[..1]),
        Err(Failure::Uncovered(0))
    ));
}

#[test]
fn rules_bind_cue_world_and_side_and_do_not_fall_back_to_a_matching_word() {
    let base = approved(FACT, &COPIES);
    let mut programs = PROGRAMS;
    programs.swap(0, 1);
    assert!(matches!(
        verify(
            Plan {
                programs: &programs,
                ..base
            },
            &SUPPORT
        ),
        Err(Failure::Roster)
    ));
    programs = PROGRAMS;
    programs[0].cue = r#"["?","ships",1]"#;
    assert!(matches!(
        verify(
            Plan {
                programs: &programs,
                ..base
            },
            &SUPPORT
        ),
        Err(Failure::Cue(0))
    ));
    programs = PROGRAMS;
    programs[0].rule_json = r#"{"pivot":0,"offset":0,"width":1,"via":null,"edge":-2}"#;
    // Negative edge -2 would index Sol, but is on the wrong side of ships.
    assert!(matches!(
        verify(
            Plan {
                programs: &programs,
                ..base
            },
            &SUPPORT
        ),
        Err(Failure::Uncovered(0))
    ));
    for raw in [
        r#"{"pivot":null,"offset":-1,"width":1,"via":null,"cue":"ships"}"#,
        r#"{"pivot":0,"offset":-1,"width":1,"via":{"shift":-1}}"#,
        r#"{"pivot":0,"offset":-1,"width":2,"via":null}"#,
        r#"{"pivot":0,"offset":-1,"width":1,"via":null,"edge":null}"#,
        r#"{"pivot":0,"offset":-1,"width":1,"via":null,"extra":1}"#,
        r#"{"pivot":0,"offset":-1,"width":1,"via":null,"offset":0}"#,
        r#"[0,-1,1,null]"#,
    ] {
        programs[0].rule_json = raw;
        assert!(matches!(
            verify(
                Plan {
                    programs: &programs,
                    ..base
                },
                &SUPPORT
            ),
            Err(Failure::Unsupported)
        ));
    }
}

#[test]
fn positive_and_negative_edges_are_not_symmetric() {
    let copies = [candidate(6, 9, S)];
    let mut p = approved("ships Sol.", &copies);
    let programs = [Program {
        rule_json: r#"{"pivot":0,"offset":0,"width":1,"via":null,"edge":-1}"#,
        ..PROGRAMS[0]
    }];
    p.programs = &programs;
    p.predictions = &FORECAST[..1];
    let support = [Support {
        id: FORECAST[0].id,
        sites: &[copies[0].address],
    }];
    assert!(verify(p, &support).is_ok());
}

#[test]
fn coalesce_equal_edge_paths_only_after_covering_every_anchor() {
    let mut p = approved("Kira ships ships.", &COPIES[..1]);
    p.programs = &PROGRAMS[1..];
    p.predictions = &FORECAST[1..];
    assert!(verify(p, &SUPPORT[1..]).is_ok());
    let mut p = approved("Kira ships ships. ships!", &COPIES[..1]);
    p.programs = &PROGRAMS[1..];
    p.predictions = &FORECAST[1..];
    assert!(matches!(
        verify(p, &SUPPORT[1..]),
        Err(Failure::Uncovered(0))
    ));
}
