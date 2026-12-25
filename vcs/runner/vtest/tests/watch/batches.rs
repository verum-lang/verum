use super::{DebouncedEventBatch, FileWatcher, RunnerConfig, WatchConfig};
use notify_debouncer_mini::{DebouncedEvent, DebouncedEventKind};

#[test]
fn batch_filters_unrelated_paths_but_keeps_later_sources() {
    let watcher = FileWatcher::new(WatchConfig::default(), RunnerConfig::default());
    let changes = |paths: &[&str]| {
        DebouncedEventBatch::Events(
            paths
                .iter()
                .map(|path| DebouncedEvent::new((*path).into(), DebouncedEventKind::Any))
                .collect(),
        )
    };
    assert!(!watcher.needs_rerun(Ok(changes(&[]))).unwrap());
    assert!(!watcher.needs_rerun(Ok(changes(&["notes.md"]))).unwrap());
    let mixed = changes(&["notes.md", "src/a.vr", "src/b.verum"]);
    assert!(watcher.needs_rerun(Ok(mixed)).unwrap());
}

#[test]
fn rescan_ignores_path_filters_and_backend_failures_are_reported() {
    let watcher = FileWatcher::new(WatchConfig::default(), RunnerConfig::default());
    let rescan = Ok(DebouncedEventBatch::Rescan);
    assert!(watcher.needs_rerun(rescan).unwrap());
    let error = notify::Error::generic("watch interrupted");
    let failure = watcher.needs_rerun(Err(error)).unwrap_err();
    assert!(failure.to_string().contains("watch interrupted"));
}
