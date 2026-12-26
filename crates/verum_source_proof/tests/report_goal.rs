//! The displayed context must close to the judgment for every source consumer.
use verum_proof::proof_checker::{Level, Term};
use verum_source_proof::{
    PROFILE, SourceOutcome, SourceReport, SourceRequest, UniverseBinding, finite, replay,
    replay_with_requires,
};

fn verified(profile: &str, source: &str, requires: bool) -> (SourceRequest, SourceReport) {
    let request = SourceRequest {
        profile: profile.into(),
        source: source.into(),
        declaration: "t".into(),
    };
    let raw = serde_json::to_vec(&request).unwrap();
    let report = if requires {
        replay_with_requires(&raw)
    } else {
        replay(&raw)
    };
    let wire = serde_json::to_vec(&report).unwrap();
    let (decoded, outcome) = SourceReport::decode_for_mode(&wire, &request, requires).unwrap();
    assert_eq!(outcome, SourceOutcome::Verified, "{:?}", decoded.diagnostic);
    (request, decoded)
}

fn refuse_change(
    input: &(SourceRequest, SourceReport),
    requires: bool,
    change: impl FnOnce(&mut SourceReport),
) {
    let (request, report) = input;
    let mut changed = SourceReport::decode_bounded(&serde_json::to_vec(report).unwrap()).unwrap();
    change(&mut changed);
    let wire = serde_json::to_vec(&changed).unwrap();
    // Every mutation remains a bounded, deserializable report.
    SourceReport::decode_bounded(&wire).unwrap();
    if !requires {
        assert!(changed.validate_for(request).is_err());
    }
    assert!(SourceReport::decode_for_mode(&wire, request, requires).is_err());
}

#[test]
fn displayed_domains_bind_both_pi_and_lambda_and_require_a_conclusion() {
    let input = verified(PROFILE, "theorem t(a:Type,x:a):a proof=x;", false);
    let different = || Term::Universe(Level::Concrete(1));
    refuse_change(&input, false, |r| r.telescope[0].domain = different());
    refuse_change(&input, false, |r| {
        let j = r.judgment.as_mut().unwrap();
        let Term::Pi(domain, _) = &mut j.statement else {
            panic!("missing Pi")
        };
        **domain = different();
        j.certificate.claimed_type = j.statement.clone();
    });
    refuse_change(&input, false, |r| {
        let Term::Lam(domain, _) = &mut r.judgment.as_mut().unwrap().certificate.term else {
            panic!("missing lambda")
        };
        **domain = different();
    });
    refuse_change(&input, false, |r| r.conclusion = None);
    refuse_change(&input, false, |r| r.conclusion = Some(different()));
}

#[test]
fn fresh_ids_allow_gaps_and_repeated_anonymous_premises_but_not_aliases() {
    let input = verified(
        PROFILE,
        "theorem t(a:Type,f:fn(a)->a) requires f==f, f==f ensures f==f { proof by assumption; }",
        false,
    );
    let entries = &input.1.telescope;
    assert_eq!(entries.len(), 4);
    assert!(entries[1].id > entries[0].id + 1);
    // The same source premise appears twice at different de Bruijn depths.
    assert!(entries[2].name.is_none() && entries[3].name.is_none());
    refuse_change(&input, false, |r| r.telescope[3].id = r.telescope[2].id);
    refuse_change(&input, false, |r| {
        let last = r.telescope[3].id;
        r.telescope[3].id = r.telescope[2].id;
        r.telescope[2].id = last;
    });
}

#[test]
fn logical_certificate_tags_must_match_the_requested_theorem() {
    let input = verified(
        PROFILE,
        "theorem t<universe u>(): forall (a:Type(u)). forall x:a. a proof by intro(a,x); exact(x);",
        false,
    );
    assert!(input.1.telescope.is_empty());
    assert_eq!(input.1.universe_bindings.len(), 1);
    for key in ["profile", "declaration"] {
        refuse_change(&input, false, |r| {
            let metadata = &mut r.judgment.as_mut().unwrap().certificate.metadata;
            metadata.insert(key.into(), "other".into());
        });
    }
}

#[test]
fn a_valid_judgment_for_a_different_declaration_cannot_be_spliced_in() {
    let source =
        "theorem t(a:Type,x:a):a proof=x; theorem other(a:Type,x:a):x==x proof by reflexivity;";
    let input = verified(PROFILE, source, false);
    let other = SourceRequest {
        declaration: "other".into(),
        profile: PROFILE.into(),
        source: source.into(),
    };
    let replacement = replay(&serde_json::to_vec(&other).unwrap());
    assert_eq!(
        replacement.validate_for(&other),
        Ok(SourceOutcome::Verified)
    );
    assert_ne!(input.1.conclusion, replacement.conclusion);
    refuse_change(&input, false, |r| {
        r.judgment = replacement.judgment;
        r.conclusion = replacement.conclusion;
        r.native = replacement.native;
        r.telescope = replacement.telescope;
    });
}

#[test]
fn finite_conclusion_is_the_entire_statement_in_both_modes() {
    for requires in [false, true] {
        let input = verified(
            finite::PROFILE,
            "fn t(x:Bool)->Bool requires x ensures result { x }",
            requires,
        );
        refuse_change(&input, requires, |r| r.conclusion = None);
        let (_, logical) = verified(PROFILE, "theorem t(a:Type,x:a):a proof=x;", false);
        refuse_change(&input, requires, |r| {
            r.telescope = logical.telescope;
        });
        refuse_change(&input, requires, |r| {
            r.universe_bindings.push(UniverseBinding {
                source: "u".into(),
                kernel: "level_0".into(),
            });
        });
    }
}
