//! Physical membership over the JSON scope produced by the external adapter.
//! The approved input is independent of the sender's copy and of the walk.
use verum_proof::{
    graph_bases::{checker_identity, replay},
    graph_provenance::{self as graph, Edge, Evidence, Failure, Goal, Input, Kind, Outcome, Proof},
};

#[path = "graph_protocol/offer.rs"]
mod offer;
use offer::*;

fn check(fixed: Input<'_>, input: Input<'_>, proof: Proof<'_>) -> Result<Outcome, Failure> {
    let checked = replay(Goal::Finite(fixed), &Evidence { input, proof })?;
    assert_eq!(checked.graph().input(), fixed);
    Ok(checked.graph().outcome())
}

#[test]
fn bridge_and_cuts_bind_the_whole_physical_table() {
    assert_ne!(checker_identity(), graph::checker_identity());
    assert_eq!(check(OFFER, OFFER, PATH), Ok(Outcome::Reachable { end: 0 }));
    for (id, side) in [(0, &[1][..]), (1, &[1, 4][..])] {
        let fixed = Input {
            revoked: Some(id),
            ..OFFER
        };
        assert_eq!(
            check(fixed, fixed, Proof::Cut(side)),
            Ok(Outcome::Separated)
        );
        assert_eq!(check(fixed, fixed, PATH), Err(Failure::InvalidPath));
    }
    for (old, new) in [
        ("14,24", "14,23"),
        ("0,10", "1,10"),
        ("0,12", "1,12"),
        ("budget=7", "budget=8"),
    ] {
        // Both scopes are well formed. A producer cannot select the other.
        let scope = SCOPE.replace(old, new);
        let changed = Input {
            scope: &scope,
            ..OFFER
        };
        assert!(check(changed, changed, PATH).is_ok());
        assert_eq!(check(OFFER, changed, PATH), Err(Failure::InputMismatch));
    }
    let unsupported = Evidence {
        input: OFFER,
        proof: PATH,
    };
    for goal in [Goal::SourceProjection, Goal::AllGraphs] {
        assert_eq!(replay(goal, &unsupported), Err(Failure::Unsupported));
    }
}

#[test]
fn opaque_graph_agreement_alone_cannot_admit_bad_addresses() {
    for (old, new) in [
        ("verum-graph-bases/1", "verum-graph-bases/2"),
        (r#""vertex":0"#, r#""vertex":1"#),
        (r#""owner":"1""#, r#""owner":"0""#),
        (r#""id":1"#, r#""id":0"#),
        (r#""id":1"#, r#""id":1,"id":1"#),
        (r#""kind":"context""#, r#""kind":"copy""#),
        (r#""question",0,10"#, r#""text",0,10"#),
        (r#""text",14,24"#, r#""question",0,10"#),
        ("14,24", "11,24"),
        ("14,24", "24,24"),
        ("0,10", "0,12"),
        ("0,10", "false,10"),
        (r#""vertex":4"#, r#""unknown":null,"vertex":4"#),
        (r#""vertex":0"#, r#""text":null,"vertex":0"#),
    ] {
        let scope = SCOPE.replace(old, new);
        assert_ne!(scope, SCOPE);
        let fixed = Input {
            scope: &scope,
            ..OFFER
        };
        let evidence = Evidence {
            input: fixed,
            proof: PATH,
        };
        assert!(graph::replay(Goal::Finite(fixed), &evidence).is_ok());
        assert_eq!(
            check(fixed, fixed, PATH),
            Err(Failure::InvalidScope),
            "{new}"
        );
    }
    let bytes = Input {
        units: "UTF-8",
        ..OFFER
    };
    assert_eq!(check(bytes, bytes, PATH), Err(Failure::InvalidScope));
    let revoked = Input {
        revoked: Some(1),
        ..OFFER
    };
    let scope = SCOPE.replace("0,10", "0,12");
    let invalid = Input {
        scope: &scope,
        ..revoked
    };
    assert_eq!(
        check(revoked, invalid, Proof::Cut(&[1, 4])),
        Err(Failure::InputMismatch)
    );
    assert_eq!(
        check(invalid, invalid, Proof::Cut(&[1, 4])),
        Err(Failure::InvalidScope)
    );
}

#[test]
fn repeated_sites_on_parallel_edges_keep_their_addresses_even_after_revocation() {
    let mut docs = DOCUMENTS;
    docs[0] = r#"{"owner":"0","text":"Lia near Edo. Which near? Lia near Edo. Which near? "}"#;
    docs[4] = r#"{"owner":"1","question":"Which near? Which near?","text":"Lia near Edo."}"#;
    let extra = concat!(
        r#",{"from":{"fact":["text",26,38],"question":["text",40,50],"vertex":0},"id":2,"kind":"context","#,
        r#""to":{"fact":["text",0,12],"question":["question",12,22],"vertex":4}}"#,
    );
    let scope = format!("{}{extra}]]", SCOPE.strip_suffix("]]").unwrap());
    let fixed = Input {
        vertices: &docs,
        edges: &[OWNER, CONTEXT, CONTEXT],
        scope: &scope,
        revoked: Some(1),
        ..OFFER
    };
    let bypass = Proof::Path(&[[0, 4], [2, 0]]);
    assert_eq!(
        check(fixed, fixed, bypass),
        Ok(Outcome::Reachable { end: 0 })
    );
    let swapped = scope.replace("0,10", "12,22");
    let other = Input {
        scope: &swapped,
        ..fixed
    };
    assert!(check(other, other, bypass).is_ok());
    assert_eq!(check(fixed, other, bypass), Err(Failure::InputMismatch));
    let missing = Input {
        scope: SCOPE,
        ..fixed
    };
    assert_eq!(check(missing, missing, bypass), Err(Failure::InvalidScope));
}

#[test]
fn neither_boundary_may_split_a_supplementary_scalar() {
    let mut docs = DOCUMENTS;
    docs[4] = r#"{"owner":"1","question":"🌱Which near?","text":"Lia near Edo."}"#;
    for (span, valid) in [
        ("2,12", true),
        ("0,2", true),
        ("1,12", false),
        ("0,1", false),
    ] {
        let scope = SCOPE.replace("0,10", span);
        let input = Input {
            vertices: &docs,
            scope: &scope,
            ..OFFER
        };
        let expected = if valid {
            Ok(Outcome::Reachable { end: 0 })
        } else {
            Err(Failure::InvalidScope)
        };
        assert_eq!(check(input, input, PATH), expected);
    }
    for raw in [
        r#"{"owner":"1","question":null,"text":"Lia near Edo. Which near?"}"#,
        r#"{"owner":"1","o\u0077ner":"1","question":"Which near?","text":"Lia near Edo."}"#,
        r#"["1","Lia near Edo.","Which near?"]"#,
    ] {
        docs[4] = raw;
        let input = Input {
            vertices: &docs,
            ..OFFER
        };
        assert_eq!(check(input, input, PATH), Err(Failure::InvalidScope));
    }
}

#[test]
fn copy_requires_the_whole_text_of_each_endpoint() {
    let scope = concat!(
        r#"["verum-graph-bases/1","copies",[{"from":{"text":["text",0,3],"vertex":0},"#,
        r#""id":0,"kind":"copy","to":{"text":["text",0,3],"vertex":1}}]]"#,
    );
    let input = Input {
        vertices: &[
            r#"{"owner":"x","text":"a🌱"}"#,
            r#"{"owner":"y","text":"a🌱"}"#,
        ],
        edges: &[Edge {
            kind: Kind::Copy,
            from: 0,
            to: 1,
        }],
        scope,
        ..OFFER
    };
    let path = Proof::Path(&[[0, 0]]);
    assert_eq!(check(input, input, path), Ok(Outcome::Reachable { end: 0 }));
    let partial = scope.replacen("0,3", "1,3", 1);
    let invalid = Input {
        scope: &partial,
        ..input
    };
    assert_eq!(check(invalid, invalid, path), Err(Failure::InvalidScope));
}
