//! Send actual terms and changed claims to the pinned independent checker.
use serde::Serialize;
use serde_json::json;
use std::{
    io::{BufWriter, Write},
    path::Path,
    process::Command,
};
use verum_common::{List, Text};
use verum_proof::{admission::Judgment, proof_checker::Term};

#[derive(Serialize)]
struct Row<'a> {
    id: Text,
    profile: &'a str,
    term: &'a Term,
    claimed_type: &'a Term,
}

#[derive(Serialize)]
struct Battery<'a> {
    schema_version: u8,
    certificates: List<Row<'a>>,
}

pub(super) fn replay(lean: &Path, label: &str, j: &Judgment, mutations: &[(&str, Term)]) {
    assert!(mutations.iter().all(|(_, t)| t != &j.statement));
    replay_controls(
        lean,
        label,
        j,
        mutations
            .iter()
            .map(|(name, claim)| (*name, &j.certificate.term, claim)),
    );
}

pub(super) fn replay_controls<'a>(
    lean: &Path,
    label: &str,
    j: &'a Judgment,
    mutations: impl IntoIterator<Item = (&'a str, &'a Term, &'a Term)>,
) {
    let mut certificates = List::new();
    let mut expected = List::new();
    certificates.push(Row {
        id: label.into(),
        profile: &j.profile,
        term: &j.certificate.term,
        claimed_type: &j.certificate.claimed_type,
    });
    expected.push(json!({"id":label,"ok":true}));
    for (name, term, changed) in mutations {
        assert!(term != &j.certificate.term || changed != &j.statement);
        let id = format!("{label}/{name}");
        expected.push(json!({"id":id,"ok":false,"error":"TypeMismatch"}));
        certificates.push(Row {
            id: id.into(),
            profile: &j.profile,
            term,
            claimed_type: changed,
        });
    }
    assert!(certificates.len() > 1);
    let battery = Battery {
        schema_version: 1,
        certificates,
    };
    let mut input = tempfile::NamedTempFile::new().unwrap();
    {
        let mut writer = BufWriter::new(input.as_file_mut());
        serde_json::to_writer(&mut writer, &battery).unwrap();
        writer.flush().unwrap();
    }
    let output = Command::new(lean)
        .arg(input.path())
        .output()
        .expect("run VERUM_LEAN_REPLAY");
    assert!(
        output.status.success(),
        "{label}: {} {:?}",
        output.status,
        std::str::from_utf8(&output.stderr)
    );
    let actual: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        actual,
        json!({"schema_version":1,"verdicts":expected}),
        "{label}"
    );
}
