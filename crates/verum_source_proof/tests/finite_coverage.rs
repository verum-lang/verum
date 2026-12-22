use std::path::Path;
use verum_source_proof::{
    SourceRequest,
    finite::{PROFILE, coverage::Coverage},
    scoped::Error,
};

fn request(positive: bool) -> SourceRequest {
    let source = "fn full(a:Bool,b:Bool,c:Bool,d:Bool,e:Bool,f:Bool,g:Bool,h:Bool,i:Bool)->Bool
        ensures result
        { !(a && b && c && d && e && f && g && h && i) || a }";
    SourceRequest {
        profile: PROFILE.into(),
        source: if positive {
            source.into()
        } else {
            source.replace(" || a", "")
        },
        declaration: "full".into(),
    }
}

#[test]
fn only_a_complete_ordered_source_bound_frontier_can_finish() {
    let mut plan = Coverage::new(&request(true)).unwrap();
    assert_eq!(plan.progress(), (0, 3));
    let first = plan.next_job().unwrap().unwrap();
    let mixed = Coverage::new(&request(false))
        .unwrap()
        .next_job()
        .unwrap()
        .unwrap();
    assert!(matches!(
        plan.replay_embedded(&mixed),
        Err(Error::Rejected(_))
    ));
    let mut damaged = plan.next_job().unwrap().unwrap();
    damaged.judgment.pop();
    assert!(matches!(
        plan.replay_embedded(&damaged),
        Err(Error::Rejected(_))
    ));
    assert!(matches!(
        plan.replay(Path::new("/nonexistent/verum-proof"), &first),
        Err(Error::Inconclusive { .. })
    ));
    assert_eq!(plan.progress(), (0, 3));
    plan.replay_embedded(&first).unwrap();
    assert!(matches!(
        plan.replay_embedded(&first),
        Err(Error::Rejected(_))
    ));
    assert_eq!(plan.progress(), (1, 3));
    let mut partial = Coverage::new(&request(true)).unwrap();
    partial.replay_embedded(&first).unwrap();
    assert!(matches!(partial.finish(), Err(Error::Inconclusive { .. })));
    while let Some(job) = plan.next_job().unwrap() {
        plan.replay_embedded(&job).unwrap();
    }
    assert!(matches!(
        plan.replay_embedded(&first),
        Err(Error::Rejected(_))
    ));
    let checked = plan.finish().unwrap();
    assert_eq!(checked.source(), &first.source);
    assert_eq!(checked.implementation().input_cases, 512);
    assert_eq!(checked.statements().len(), 1);
    let original = verum_source_proof::replay(&serde_json::to_vec(&request(true)).unwrap());
    assert_eq!(
        checked.statements()[0],
        original.judgment.unwrap().statement
    );
}

#[test]
fn last_tuple_cannot_disappear_in_a_join() {
    let mut plan = Coverage::new(&request(false)).unwrap();
    let job = plan.next_job().unwrap().unwrap();
    plan.replay_embedded(&job).unwrap();
    let job = plan.next_job().unwrap().unwrap();
    assert!(
        matches!(plan.replay_embedded(&job), Err(Error::Rejected(message)) if message.contains("type_mismatch"))
    );
    assert_eq!(plan.progress(), (1, 3));
    assert!(plan.finish().is_err());
}

#[test]
fn four_choices_per_entry_cover_all_eight_independent_entries() {
    // An unrestricted table with two output bits and three input bits.
    // Evaluate a law depending on every entry. No inferred symmetry or
    // external enumeration is allowed to remove a table from the domain.
    let request = SourceRequest {
        profile: PROFILE.into(),
        declaration: "table".into(),
        source: "type Pair is O | L | R | B;
            fn both(x:Pair)->Bool { match x { Pair.B=>true, _=>false } }
            fn table(a:Pair,b:Pair,c:Pair,d:Pair,e:Pair,f:Pair,g:Pair,h:Pair)->Bool
                ensures result
            {
                let p = both(a) && both(b) && both(c) && both(d);
                let q = both(e) && both(f) && both(g) && both(h);
                !(p && q) == (!p || !q)
            }"
        .into(),
    };
    let ordinary = verum_source_proof::replay(&serde_json::to_vec(&request).unwrap());
    assert_eq!(ordinary.status, "inconclusive");
    assert_eq!(ordinary.diagnostic.unwrap().code, "finite_case_limit");
    let mut coverage = Coverage::new(&request).unwrap();
    // 256 leaf certificates + 64 + 16 + 4 + 1 joins.
    assert_eq!(coverage.progress(), (0, 341));
    while let Some(job) = coverage.next_job().unwrap() {
        coverage.replay_embedded(&job).unwrap();
    }
    let result = coverage.finish().unwrap();
    assert_eq!(result.implementation().input_cases, 65_536);
    assert_eq!(result.statements().len(), 1);
}

#[test]
fn guarded_call_and_helper_contract_must_have_their_own_proofs() {
    let mut input = SourceRequest {
        profile: PROFILE.into(),
        declaration: "caller".into(),
        source: "fn guarded(x:Bool)->Bool requires x ensures result { x }
            fn caller(x:Bool)->Bool ensures result { if x { guarded(x) } else { true } }"
            .into(),
    };
    for mutation in ["", "requires", "body"] {
        let original = input.source.clone();
        input.source = match mutation {
            "requires" => original.replace("if x", "if !x"),
            "body" => original.replace("{ x }", "{ !x }"),
            _ => original.clone(),
        };
        let mut coverage = Coverage::new(&input).unwrap();
        let mut rejected = false;
        while let Some(job) = coverage.next_job().unwrap() {
            match coverage.replay_embedded(&job) {
                Ok(()) => {}
                Err(Error::Rejected(message)) if message.contains("type_mismatch") => {
                    rejected = true;
                    break;
                }
                failure => panic!("unexpected replay result {failure:?}"),
            }
        }
        if mutation.is_empty() {
            let checked = coverage.finish().unwrap();
            assert!(checked.statements().len() >= 3);
            assert_eq!(
                checked.implementation().obligations.len(),
                checked.statements().len()
            );
        } else {
            assert!(rejected);
            assert!(coverage.finish().is_err());
        }
        input.source = original;
    }
}

#[test]
fn excessive_partitions_fail_before_issuing_a_job() {
    let mut input = request(true);
    input.source = input.source.replace(
        "i:Bool",
        "i:Bool,j:Bool,k:Bool,l:Bool,m:Bool,n:Bool,o:Bool,p:Bool,q:Bool,r:Bool",
    );
    assert!(matches!(
        Coverage::new(&input),
        Err(Error::Inconclusive {
            code: "finite_coverage_limit",
            ..
        })
    ));
}
