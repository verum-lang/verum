use super::{SourceCheckOutcome, require_complete_roster};
use verum_ast::{FileId, Module};
use verum_common::{List, Text};

#[test]
fn an_unwritten_or_misplaced_slot_is_not_a_clean_source_check() {
    let source = |name: &str, id| {
        (
            Text::from(name),
            Text::from(format!("{name}.vr")),
            Module::new(List::new(), FileId::new(id), Default::default()),
        )
    };
    let sources = [source("first", 0), source("second", 1)];
    let checked = |id| SourceCheckOutcome {
        checked: Some(FileId::new(id)),
        ..Default::default()
    };
    require_complete_roster(&sources, &[checked(0), checked(1)]).unwrap();
    for second in [SourceCheckOutcome::default(), checked(0)] {
        let err = require_complete_roster(&sources, &[checked(0), second]).unwrap_err();
        assert!(err.to_string().contains("second.vr"), "{err}");
    }
    assert!(require_complete_roster(&sources, &[checked(0)]).is_err());
}
