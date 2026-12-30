//! Reviewed projection of GST bc799b70, LeaseCore.lean 17–23 and 38–42.
//! The manifest hashes the four source pins in bytewise path order as
//! "<sha256>  <path>\n". Projection establishes a fixture, not source extraction.
use serde::Deserialize;
use verum_proof::clause_intent::{Sort, Token, Token::*};
use verum_proof::difference::{
    Conclusion::{Sat, Unsat},
    Evidence::{Cycle, Model},
    Failure::WrongInput,
    Request, Role, Row, replay,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Approval {
    manifest: [u8; 32],
    origin: i64,
    credit: [i64; 4],
    old_new: [[i64; 2]; 4],
    cases: [([bool; 4], Option<[i64; 5]>); 16],
}

// SHA-256 of the reviewed independent input, including its final LF
// fa29a0e275bf2bf83d22fd5bbfbeab0e489969c6f0265414154572005f1a31dd
const REVIEWED: &str = r#"{
    "manifest": [155,213,50,5,67,101,56,203,198,11,189,218,70,182,122,239,116,213,188,55,255,226,225,23,94,133,146,60,134,50,39,255],
    "origin": 0,
    "credit": [1,1,1,1],
    "old_new": [[1,2],[1,2],[1,3],[20,0]],
    "cases": [
        [[false,false,false,false],[0,-2,-1,1,-19]],
        [[true,false,false,false],[0,1,-1,1,-19]],
        [[false,true,false,false],[0,-2,-1,1,-19]],
        [[true,true,false,false],null],
        [[false,false,true,false],[0,-2,-1,1,-19]],
        [[true,false,true,false],[0,1,-1,1,-19]],
        [[false,true,true,false],[0,-2,-1,1,-19]],
        [[true,true,true,false],null],
        [[false,false,false,true],[0,-2,-1,1,-19]],
        [[true,false,false,true],[0,1,-1,1,-19]],
        [[false,true,false,true],[0,-2,-1,1,-19]],
        [[true,true,false,true],null],
        [[false,false,true,true],[0,-2,-1,1,-19]],
        [[true,false,true,true],[0,1,-1,1,-19]],
        [[false,true,true,true],[0,-2,-1,1,-19]],
        [[true,true,true,true],null]
    ]
}"#;

#[test]
fn pinned_inputs_reject_a_different_last_step_even_when_the_conflict_is_unchanged() {
    let reference: Approval = serde_json::from_str(REVIEWED).unwrap();
    let vars = ["k0", "k1", "k2", "k3", "k4"].map(|name| (name, Sort::Int));
    let labels = ["B0", "B1", "B2", "B3", "B4", "E1", "E2", "E3", "E4"];
    // Expand the constant first predecessor to a separate k0 = 0.
    let fixed: [[Token; 3]; 5] = std::array::from_fn(|i| {
        if i == 0 {
            [Var(0), Int(reference.origin), Eq]
        } else {
            [Var(i as u16), Int(reference.credit[i - 1]), Le]
        }
    });
    let steps: [[Token; 7]; 4] = std::array::from_fn(|i| {
        let [old, new] = reference.old_new[i];
        [
            Var(i as u16 + 1),
            Var(i as u16),
            Int(new),
            Add,
            Int(old),
            Sub,
            Eq,
        ]
    });
    for (mask, (enabled, witness)) in reference.cases.iter().enumerate() {
        let inventory: [Row<'_>; 9] = std::array::from_fn(|i| {
            let (role, formula): (_, &[Token]) = if i < 5 {
                (Role::Fixed, &fixed[i][..])
            } else {
                let role = if enabled[i - 5] {
                    Role::Enabled
                } else {
                    Role::Disabled
                };
                (role, &steps[i - 5][..])
            };
            Row {
                label: labels[i],
                role,
                formula,
            }
        });
        let approved = Request {
            source_manifest_sha256: reference.manifest,
            variables: &vars,
            rows: &inventory,
        };

        // Decode the sender's manifest and construct its request only after
        // fixing the reviewed statement. No submitted fields enter approval.
        let digest = "9bd53205436538cbc60bbdda46b67aef74d5bc37ffe2e1175e85923c863227ff";
        let sent = super::rows(mask as u8);
        let candidate = Request {
            source_manifest_sha256: std::array::from_fn(|i| {
                u8::from_str_radix(&digest[2 * i..2 * i + 2], 16).unwrap()
            }),
            variables: &super::VARIABLES,
            rows: &sent,
        };
        let (proof, expected) = match witness {
            Some(values) => (Model(values), Sat),
            None => (Cycle(&super::CONFLICT), Unsat),
        };
        assert_eq!(replay(approved, candidate, proof), Ok(expected), "{mask}");
        if mask == 3 {
            // Deleting each marked occurrence from the full inventory keeps
            // both alternative labels in scope for the lower-bound check.
            let without_first = reference.cases[14].1.as_ref().unwrap();
            let without_second = reference.cases[13].1.as_ref().unwrap();
            super::minimum::reviewed(approved, candidate, &[without_first, without_second]);
        }
        let mut changed = sent;
        changed[8].formula = &[Var(4), Var(3), Int(0), Add, Int(19), Sub, Eq];
        let shifted = Request {
            rows: &changed,
            ..candidate
        };
        assert_eq!(replay(approved, shifted, proof), Err(WrongInput), "{mask}");
        if mask == 15 {
            // The sender's change lies outside every cited conflict step.
            for index in [2, 6, 5, 0] {
                assert_eq!(approved.rows[index], shifted.rows[index]);
            }
            assert_eq!(expected, Unsat);
        }
        if mask == 4 {
            let mut extra = [super::fixed("floor", &[Int(0), Var(2), Le]); 10];
            extra[..9].copy_from_slice(&sent);
            let strong = Request {
                rows: &extra,
                ..candidate
            };
            assert_eq!(replay(approved, strong, proof), Err(WrongInput));
            assert_eq!(expected, Sat);
        }
    }
}
