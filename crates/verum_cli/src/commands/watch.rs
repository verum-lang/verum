// Watch command - rebuild projects or re-run standalone scripts on file changes

use crate::error::Result;
use crate::ui;
use crossbeam_channel::unbounded;
use notify::{Event, EventKind, RecursiveMode, Watcher};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};
use verum_common::{List, Text};

const DEBOUNCE_WINDOW: Duration = Duration::from_millis(150);

/// Watch a project (running `build` / `test` / `run`) or a standalone `.vr` script.
#[allow(dead_code)]
pub fn execute(command: &str, clear: bool) -> Result<()> {
    execute_with_options(command, clear, false, List::new())
}

/// Watch a project or standalone `.vr` script with debouncing and optional AOT tier.
pub fn execute_with_options(
    target: &str,
    clear: bool,
    aot: bool,
    args: List<Text>,
) -> Result<()> {
    let candidate = Path::new(target);
    if is_script_watch_target(target, candidate) {
        return watch_script(candidate, clear, aot, args);
    }
    watch_project(target, clear)
}

fn is_script_watch_target(target: &str, path: &Path) -> bool {
    !matches!(target, "build" | "test" | "run")
        && (path.is_file() || target.ends_with(".vr"))
}

fn event_is_relevant_change(event: &Event, watch_file: Option<&Path>) -> bool {
    if event.need_rescan() {
        return true;
    }
    match event.kind {
        EventKind::Modify(_) | EventKind::Create(_) | EventKind::Remove(_) => {}
        _ => return false,
    }
    if event.paths.is_empty() {
        return true;
    }
    event.paths.iter().any(|p| {
        if let Some(target_file) = watch_file {
            if p == target_file || p.file_name() == target_file.file_name() {
                return true;
            }
        }
        matches!(
            p.extension().and_then(|e| e.to_str()),
            Some("vr" | "toml")
        )
    })
}

// On macOS current_exe() can retain the launcher symlink. Pin the actual
// installation before subscribing and reuse the command across edits.
fn run_command(launcher: &Path) -> std::io::Result<Command> {
    let mut command = Command::new(launcher.canonicalize()?);
    command.arg("run");
    Ok(command)
}

fn script_command(
    launcher: &Path,
    script: &Path,
    aot: bool,
    args: &[Text],
) -> std::io::Result<Command> {
    let mut command = run_command(launcher)?;
    command
        .arg(if aot { "--aot" } else { "--interp" })
        .arg(script);
    if !args.is_empty() {
        command.arg("--").args(args.iter().map(Text::as_str));
    }
    Ok(command)
}

fn watch_script(script_path: &Path, clear: bool, aot: bool, args: List<Text>) -> Result<()> {
    if !script_path.is_file() {
        return Err(crate::error::CliError::FileNotFound(
            script_path.display().to_string(),
        ));
    }
    let canonical = script_path
        .canonicalize()
        .unwrap_or_else(|_| script_path.to_path_buf());
    let watch_dir: PathBuf = canonical
        .parent()
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));
    let mut command = script_command(&std::env::current_exe()?, &canonical, aot, args.as_slice())?;

    ui::step(&format!(
        "Watching script {} ({})",
        script_path.display(),
        if aot { "Tier 1 AOT" } else { "Tier 0 interpreter" }
    ));

    // Register the filesystem watcher BEFORE the initial run so edits made
    // while the first compile is in flight are queued rather than dropped.
    let (tx, rx) = unbounded();
    let mut watcher = notify::recommended_watcher(move |res: notify::Result<Event>| {
        if let Ok(event) = res {
            let _ = tx.send(event);
        }
    })?;
    watcher.watch(&watch_dir, RecursiveMode::NonRecursive)?;

    let mut run_once = || {
        if clear {
            print!("\x1B[2J\x1B[1;1H");
        }
        // Spawn a child `verum run` process so `exit(code)`, panics, signals,
        // or cached Tier-1 AOT `execve` can never terminate the watch loop.
        match command.status() {
            Ok(status) if status.success() => ui::success("Done"),
            Ok(status) => match status.code() {
                Some(code) => ui::warn(&format!("Exited with status {code}")),
                None => ui::warn("Terminated by signal"),
            },
            Err(e) => ui::error(&format!("failed to invoke verum: {e}")),
        }
        println!();
        ui::info("Waiting for changes... (Ctrl+C to stop)");
    };

    // Execute once immediately on startup (matches bun/deno `--watch`).
    run_once();

    let mut last_run = Instant::now() - DEBOUNCE_WINDOW;
    for event in &rx {
        if !event_is_relevant_change(&event, Some(&canonical)) {
            continue;
        }
        if last_run.elapsed() < DEBOUNCE_WINDOW {
            continue;
        }
        // Drain burst events emitted for a single atomic editor save.
        std::thread::sleep(Duration::from_millis(30));
        while rx.try_recv().is_ok() {}
        last_run = Instant::now();
        ui::step(&format!("Change detected, re-running {}...", script_path.display()));
        run_once();
    }

    Ok(())
}

fn watch_project(command: &str, clear: bool) -> Result<()> {
    let mut run = match command {
        "run" => Some(run_command(&std::env::current_exe()?)?),
        _ => None,
    };
    ui::step(&format!("Watching for changes (running '{}')", command));

    let (tx, rx) = unbounded();
    let mut watcher = notify::recommended_watcher(move |res: notify::Result<Event>| {
        if let Ok(event) = res {
            let _ = tx.send(event);
        }
    })?;

    let manifest_dir = crate::config::Manifest::find_manifest_dir()?;
    watcher.watch(&manifest_dir.join("src"), RecursiveMode::Recursive)?;

    ui::info("Watching for file changes... (Ctrl+C to stop)");

    let mut last_run = Instant::now() - DEBOUNCE_WINDOW;
    for event in &rx {
        if !event_is_relevant_change(&event, None) {
            continue;
        }
        if last_run.elapsed() < DEBOUNCE_WINDOW {
            continue;
        }
        std::thread::sleep(Duration::from_millis(30));
        while rx.try_recv().is_ok() {}
        last_run = Instant::now();

        if clear {
            print!("\x1B[2J\x1B[1;1H");
        }

        ui::step("Files changed, rebuilding...");

        let result = match (command, run.as_mut()) {
            ("build", _) => crate::commands::build::execute(
                None,
                None,
                None,
                false,
                crate::config::LlvmConfig::default(),
                None,
                false,
                false,
                false,
                None,
                false,
                None,
                false,
                false,
                false,
                verum_compiler::options::EmitMode::Binary,
                None, // emit_output
                false,
                false,
                None,
                verum_compiler::lint::LintConfig::default(),
                false,
            ),
            ("test", _) => {
                crate::commands::test::execute(crate::commands::test::TestOptions::default())
            }
            // Re-read project policy on every run. A manifest may switch
            // tiers while the watcher is alive. Never replace the watcher
            // itself with a native worker or the resulting program.
            ("run", Some(run)) => {
                run.status()
                    .map_err(crate::error::CliError::from)
                    .and_then(|status| {
                        if status.success() {
                            Ok(())
                        } else {
                            Err(crate::error::CliError::Custom(format!(
                                "verum run exited with {status}"
                            )))
                        }
                    })
            }
            _ => {
                ui::warn(&format!("Unknown command: {}", command));
                continue;
            }
        };

        match result {
            Ok(_) => ui::success("Done"),
            Err(e) => ui::error(&format!("{}", e)),
        }

        println!();
        ui::info("Waiting for changes...");
    }

    Ok(())
}

#[cfg(test)]
#[path = "../../tests/fixtures/watch_commands.rs"]
mod watch_commands;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn script_watch_target_distinguishes_files_from_project_commands() {
        assert!(!is_script_watch_target("build", Path::new("build")));
        assert!(!is_script_watch_target("test", Path::new("test")));
        assert!(!is_script_watch_target("run", Path::new("run")));
        assert!(is_script_watch_target("hello.vr", Path::new("hello.vr")));
        assert!(is_script_watch_target("./scripts/deploy.vr", Path::new("./scripts/deploy.vr")));
    }

    #[test]
    fn relevant_change_filters_non_verum_noise() {
        let modify_vr = Event {
            kind: EventKind::Modify(notify::event::ModifyKind::Data(
                notify::event::DataChange::Content,
            )),
            paths: vec![PathBuf::from("/tmp/app.vr")],
            attrs: Default::default(),
        };
        assert!(event_is_relevant_change(&modify_vr, Some(Path::new("/tmp/app.vr"))));

        let access_ev = Event {
            kind: EventKind::Access(notify::event::AccessKind::Read),
            paths: vec![PathBuf::from("/tmp/app.vr")],
            attrs: Default::default(),
        };
        assert!(!event_is_relevant_change(&access_ev, Some(Path::new("/tmp/app.vr"))));

        let unrelated = Event {
            kind: EventKind::Modify(notify::event::ModifyKind::Data(
                notify::event::DataChange::Content,
            )),
            paths: vec![PathBuf::from("/tmp/notes.txt")],
            attrs: Default::default(),
        };
        assert!(!event_is_relevant_change(&unrelated, Some(Path::new("/tmp/app.vr"))));
    }
}
