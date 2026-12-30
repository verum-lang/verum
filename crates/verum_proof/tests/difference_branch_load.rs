//! External approval is created before reading any submitted proof.
use verum_proof::{
    admission::{MAX_BYTES, MAX_DEPTH, MAX_NODES},
    clause_intent::Sort,
    difference::{
        Conclusion::{Sat, Unsat},
        Evidence::{Cycle, Model},
        Failure,
        Role::{Disabled, Enabled, Fixed},
        Step::Forward as F,
    },
    difference_branch::{
        self as branch,
        Atom::{Le, Ne},
        Case, Request, Row,
        Term::{Int, Var},
    },
    difference_branch_load::{Error, packet, replay},
};

fn rows() -> [Row<'static>; 3] {
    [
        Row {
            label: "floor",
            role: Fixed,
            any: &[Le(Int(0), Var(0))],
        },
        Row {
            label: "ceiling",
            role: Disabled,
            any: &[Le(Var(0), Int(0))],
        },
        Row {
            label: "denial",
            role: Fixed,
            any: &[Ne(Var(0), Int(0))],
        },
    ]
}

fn request<'a>(rows: &'a [Row<'a>]) -> Request<'a> {
    Request {
        source_manifest_sha256: [12; 32],
        variables: &[("x", Sort::Int)],
        rows,
    }
}

fn encode(goal: Request<'_>, cases: &[Case<'_>]) -> Box<[u8]> {
    serde_json::to_vec(&packet(goal, cases))
        .unwrap()
        .into_boxed_slice()
}

const NEG: Case<'static> = Case {
    index: 0,
    evidence: Cycle(&[F(2), F(0)]),
};
const POS: Case<'static> = Case {
    index: 1,
    evidence: Model(&[1]),
};
const CAP: Case<'static> = Case {
    index: 1,
    evidence: Cycle(&[F(1), F(2)]),
};

#[test]
fn proof_is_checked_against_an_independent_goal() {
    let input = rows();
    let expected = request(&input);
    for x in [1, 2] {
        let alternative = Case {
            index: 1,
            evidence: Model(&[x]),
        };
        let saved = encode(request(&rows()), &[NEG, alternative]);
        assert_eq!(replay(expected, &saved), Ok(Sat));
    }
    let invalid = Case {
        index: 1,
        evidence: Model(&[0]),
    };
    assert_eq!(
        replay(expected, &encode(expected, &[NEG, invalid])),
        Err(Error::Replay(branch::Error::Branch(
            1,
            Failure::FalseRow(2)
        )))
    );
    assert_eq!(
        replay(expected, &encode(expected, &[NEG])),
        Err(Error::Replay(branch::Error::Coverage))
    );
    assert_eq!(
        replay(expected, &encode(expected, &[NEG, CAP])),
        Err(Error::Replay(branch::Error::Branch(
            1,
            Failure::InactiveRow(1)
        )))
    );

    let mut other = input;
    other[1].role = Enabled;
    let changed = request(&other);
    let proof = encode(changed, &[NEG, CAP]);
    assert_eq!(replay(changed, &proof), Ok(Unsat));
    assert_eq!(replay(expected, &proof), Err(Error::WrongInputOrEncoding));

    let mut permuted = other;
    permuted.swap(0, 1);
    let moved = request(&permuted);
    let first = Case {
        index: 0,
        evidence: Cycle(&[F(2), F(1)]),
    };
    let second = Case {
        index: 1,
        evidence: Cycle(&[F(0), F(2)]),
    };
    let proof = encode(moved, &[first, second]);
    assert_eq!(replay(moved, &proof), Ok(Unsat));
    assert_eq!(replay(changed, &proof), Err(Error::WrongInputOrEncoding));
}

#[test]
fn neither_a_copied_digest_nor_a_changed_one_rebinds_a_proof() {
    let input = rows();
    let expected = request(&input);
    let mut different = input;
    different[0].any = &[Le(Int(1), Var(0))];
    for stamp in [[12; 32], [13; 32]] {
        let candidate = Request {
            source_manifest_sha256: stamp,
            ..request(&different)
        };
        let proof = encode(candidate, &[NEG, POS]);
        assert_eq!(replay(candidate, &proof), Ok(Sat));
        assert_eq!(replay(expected, &proof), Err(Error::WrongInputOrEncoding));
    }
    let mut hidden = input;
    hidden[1].any = &[Le(Var(0), Int(1))];
    let shifted = Request {
        source_manifest_sha256: [14; 32],
        ..expected
    };
    for variant in [request(&hidden), shifted] {
        assert_eq!(
            replay(expected, &encode(variant, &[NEG, POS])),
            Err(Error::WrongInputOrEncoding)
        );
    }
}

#[test]
fn strict_envelope_and_budgets_precede_replay() {
    let input = rows();
    let goal = request(&input);
    let saved = serde_json::to_string(&packet(goal, &[NEG, POS])).unwrap();
    let mutation = |key: &str, replacement: &str| {
        let changed = saved.replacen(key, replacement, 1);
        assert_ne!(saved, changed);
        replay(goal, changed.as_bytes())
    };
    assert_eq!(
        mutation(branch::PROFILE, "other/1"),
        Err(Error::WrongProfile)
    );
    assert_eq!(
        mutation(branch::checker_identity().to_hex().as_str(), "other"),
        Err(Error::WrongChecker)
    );
    assert_eq!(
        mutation(r#""cases":"#, r#""result":"Sat","cases":"#),
        Err(Error::Malformed)
    );
    assert_eq!(
        mutation(r#""index":0"#, r#""index":0,"index":0"#),
        Err(Error::Malformed)
    );
    assert_eq!(
        mutation(r#""rows":"#, r#""rows":[],"rows":"#),
        Err(Error::WrongInputOrEncoding)
    );
    assert_eq!(
        mutation(r#""rows":"#, r#""extra":0,"rows":"#),
        Err(Error::WrongInputOrEncoding)
    );
    assert!(replay(goal, &saved.as_bytes()[..saved.len() - 1]).is_err());
    assert_eq!(
        replay(goal, format!("{saved}\n").as_bytes()),
        Err(Error::WrongInputOrEncoding)
    );
    let huge: Box<[_]> = std::iter::repeat_n(0_i64, MAX_NODES + 1).collect();
    let case = Case {
        index: 1,
        evidence: Model(&huge),
    };
    assert_eq!(
        replay(goal, &encode(goal, &[NEG, case])),
        Err(Error::ResourceExhausted)
    );
    for bad in [" ".repeat(MAX_BYTES + 1), "[".repeat(MAX_DEPTH + 1)] {
        assert_eq!(replay(goal, bad.as_bytes()), Err(Error::ResourceExhausted));
    }
}
