//! Opt-in review artifacts. Keep partial runs private and publish the
//! index last, only after all three complete manifests have replayed.
use serde::Serialize;
use std::{env, fs, io::Write, path::PathBuf};
use tempfile::NamedTempFile;
use verum_common::{List, Maybe, Text};
use verum_gst_reduction::{Manifest, RowEvidence, Segment};
use verum_proof::admission::{Judgment, Report};
use verum_source_proof::sha256;

#[derive(Serialize)]
pub(super) struct Control {
    pub mutation: &'static str,
    pub judgment: Judgment,
    pub native: Report,
}

#[derive(Serialize)]
struct Record<'a> {
    schema: &'static str,
    label: &'a str,
    input_json: &'a str,
    manifest: &'a Manifest,
    manifest_sha256: Text,
    segment: &'a Segment,
    finite: &'a Judgment,
    statement_sha256: Text,
    original: &'a Judgment,
    native: &'a Report,
    substitutions: &'a [Control],
}

pub(super) struct Export {
    directory: PathBuf,
    pending: List<(NamedTempFile, Text, Text)>,
}

impl Export {
    pub fn open() -> Maybe<Self> {
        let directory = PathBuf::from(env::var_os("VERUM_GST_ROW_EXPORT")?);
        assert!(
            directory.is_absolute() && fs::read_dir(&directory).unwrap().next().is_none(),
            "VERUM_GST_ROW_EXPORT must be an absolute path to an empty directory"
        );
        Some(Self {
            directory,
            pending: List::new(),
        })
    }

    pub fn add(
        &mut self,
        label: &str,
        input: &[u8],
        manifest: &Manifest,
        row: &RowEvidence<'_>,
        controls: &[Control],
    ) {
        let record = Record {
            schema: "verum-gst-row-pairs/1",
            label,
            input_json: std::str::from_utf8(input).unwrap(),
            manifest,
            manifest_sha256: sha256(&serde_json::to_vec(manifest).unwrap()).into(),
            segment: row.segment,
            finite: row.finite,
            statement_sha256: sha256(&serde_json::to_vec(&row.judgment.statement).unwrap()).into(),
            original: &row.judgment,
            native: &row.native,
            substitutions: controls,
        };
        let bytes = serde_json::to_vec(&record).unwrap();
        let mut file = NamedTempFile::new_in(&self.directory).unwrap();
        file.write_all(&bytes).unwrap();
        self.pending
            .push((file, format!("{label}.json").into(), sha256(&bytes).into()));
    }

    pub fn finish(self) {
        assert_eq!(self.pending.len(), 9);
        let mut index = List::new();
        for (file, name, hash) in self.pending {
            file.persist_noclobber(self.directory.join(name.as_str()))
                .unwrap();
            index.push(serde_json::json!({"file":name,"sha256":hash}));
        }
        let contents = serde_json::json!({"schema":"verum-gst-row-index/1","entries":index});
        let file = NamedTempFile::new_in(&self.directory).unwrap();
        serde_json::to_writer_pretty(file.as_file(), &contents).unwrap();
        file.persist_noclobber(self.directory.join("index.json"))
            .unwrap();
    }
}
