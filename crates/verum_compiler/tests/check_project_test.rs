//! Tests for the check_project() method in the compilation pipeline.
//!
//! This tests multi-file type checking without code generation.

use anyhow::Result;
use std::path::PathBuf;
use tempfile::TempDir;
use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

/// Test check_project() with a simple single-file project
#[test]
fn test_check_project_single_file() -> Result<()> {
    let temp_dir = TempDir::new()?;
    let main_file = temp_dir.path().join("main.vr");

    // Write a simple Verum file
    std::fs::write(
        &main_file,
        r#"
fn add(a: Int, b: Int) -> Int {
    a + b
}

fn main() -> Int {
    add(10, 20)
}
"#,
    )?;

    // Create session
    let options = CompilerOptions {
        input: main_file.clone(),
        output: PathBuf::new(),
        verbose: 0,
        ..Default::default()
    };

    let mut session = Session::new(options);
    let mut pipeline = CompilationPipeline::new_check(&mut session);

    // Run check_project
    let result = pipeline.check_project()?;

    // Verify results
    assert_eq!(result.files_checked, 1, "Should check 1 file");
    assert!(result.types_inferred > 0, "Should infer some types");
    assert_eq!(result.errors, 0, "Should have no errors");
    assert!(result.is_ok(), "Check should succeed");

    println!("Check result: {}", result.summary());

    Ok(())
}

/// Test check_project() with multiple files
#[test]
fn test_check_project_multi_file() -> Result<()> {
    let temp_dir = TempDir::new()?;

    // Create main.vr
    let main_file = temp_dir.path().join("main.vr");
    std::fs::write(
        &main_file,
        r#"
fn add(a: Int, b: Int) -> Int {
    a + b
}

fn main() -> Int {
    add(5, 10)
}
"#,
    )?;

    // Create utils.vr (separate file, no imports for simplicity)
    let utils_file = temp_dir.path().join("utils.vr");
    std::fs::write(
        &utils_file,
        r#"
pub fn multiply(a: Int, b: Int) -> Int {
    a * b
}

pub fn square(x: Int) -> Int {
    multiply(x, x)
}
"#,
    )?;

    // Create session
    let options = CompilerOptions {
        input: main_file.clone(),
        output: PathBuf::new(),
        verbose: 0,
        ..Default::default()
    };

    let mut session = Session::new(options);
    let mut pipeline = CompilationPipeline::new_check(&mut session);

    // Run check_project
    let result = pipeline.check_project()?;

    // Verify results
    assert_eq!(result.files_checked, 2, "Should check 2 files");
    assert!(result.types_inferred > 0, "Should infer some types");

    println!("Multi-file check result: {}", result.summary());

    Ok(())
}

/// Test check_project() with empty directory
#[test]
fn test_check_project_empty() -> Result<()> {
    let temp_dir = TempDir::new()?;
    let dummy_file = temp_dir.path().join("dummy.txt");
    std::fs::write(&dummy_file, "not a verum file")?;

    // Create session
    let options = CompilerOptions {
        input: dummy_file.clone(),
        output: PathBuf::new(),
        verbose: 0,
        ..Default::default()
    };

    let mut session = Session::new(options);
    let mut pipeline = CompilationPipeline::new_check(&mut session);

    // Run check_project
    let result = pipeline.check_project()?;

    // Verify results
    assert_eq!(result.files_checked, 0, "Should check 0 files");
    assert_eq!(result.types_inferred, 0, "Should infer 0 types");
    assert!(result.is_ok(), "Check should succeed (vacuously)");

    Ok(())
}

/// Test check_project() with type errors
#[test]
fn test_check_project_with_errors() -> Result<()> {
    let temp_dir = TempDir::new()?;
    let main_file = temp_dir.path().join("main.vr");

    // Write a Verum file with type errors
    std::fs::write(
        &main_file,
        r#"
fn add(a: Int, b: Int) -> Int {
    a + b
}

fn main() -> Int {
    // Type error: passing Text to function expecting Int
    add("hello", "world")
}
"#,
    )?;

    // Create session
    let options = CompilerOptions {
        input: main_file.clone(),
        output: PathBuf::new(),
        verbose: 0,
        ..Default::default()
    };

    let mut session = Session::new(options);
    let mut pipeline = CompilationPipeline::new_check(&mut session);

    // Run check_project - should not panic, but may have errors
    let result = pipeline.check_project();

    // The check itself should succeed (not crash), but may report errors
    match result {
        Ok(check_result) => {
            println!("Check completed with result: {}", check_result.summary());
            assert_eq!(check_result.files_checked, 1, "Should check 1 file");
        }
        Err(e) => {
            // It's also acceptable to fail during parsing/type checking
            println!("Check failed (expected): {}", e);
        }
    }

    Ok(())
}

/// T5637 / M4C: Persistent CLI CheckCache warm hit, warning replay, edit
/// invalidation, and guarantee that failing runs are never cached.
#[test]
fn t5637_check_cache_warm_hit_warning_replay_invalidation_and_never_caches_errors() -> Result<()> {
    let temp_dir = TempDir::new()?;
    let root = temp_dir.path();
    std::fs::write(
        root.join("verum.toml"),
        "[cog]\nname = \"cachedemo\"\nversion = \"0.1.0\"\n",
    )?;
    std::fs::create_dir_all(root.join("src"))?;
    let main_file = root.join("src/main.vr");

    // 1. Clean project with an attribute warning -> cold run writes v1.bin.
    std::fs::write(
        &main_file,
        r#"
@unknown_cache_test_attr
fn helper(a: Int, b: Int) -> Int {
    a + b
}

fn main() -> Int {
    helper(10, 20)
}
"#,
    )?;

    let run_check = || -> Result<(verum_compiler::CheckResult, usize, Vec<String>)> {
        let options = CompilerOptions {
            input: root.join("src"),
            output: PathBuf::new(),
            verbose: 0,
            ..Default::default()
        };
        let mut session = Session::new(options);
        let mut pipeline = CompilationPipeline::new_check(&mut session);
        let res = pipeline.check_project()?;
        let warn_count = session.warning_count();
        let diag_msgs: Vec<String> = session
            .diagnostics()
            .into_iter()
            .map(|d| d.message().to_string())
            .collect();
        Ok((res, warn_count, diag_msgs))
    };

    let (cold, cold_warns, cold_msgs) = run_check()?;
    assert_eq!(cold.files_checked, 1);
    assert_eq!(cold.errors, 0);
    assert!(cold.types_inferred > 0);
    let cache_path = root.join("target/.verum-check-cache/v1.bin");
    assert!(cache_path.is_file(), "clean check must persist v1.bin cache");

    // 2. Warm run hits cache and replays identical counts and warnings.
    let (warm, warm_warns, warm_msgs) = run_check()?;
    assert_eq!(warm.files_checked, cold.files_checked);
    assert_eq!(warm.types_inferred, cold.types_inferred);
    assert_eq!(warm.errors, 0);
    assert_eq!(warm.warnings, cold.warnings);
    assert_eq!(warm_warns, cold_warns);
    assert_eq!(warm_msgs, cold_msgs);

    // 3. Introducing a type error invalidates the cache and reports the error.
    std::fs::write(
        &main_file,
        r#"
fn helper(a: Int, b: Int) -> Int {
    a + b
}

fn main() -> Int {
    let bad: Int = "not_an_int";
    helper(bad, 20)
}
"#,
    )?;
    let (err_first, _, _) = run_check()?;
    assert!(
        err_first.errors > 0,
        "edited file with type error must invalidate cache and report error"
    );

    // 4. Running again with the same broken source must STILL report the error
    //    (errors are NEVER cached as clean).
    let (err_second, _, _) = run_check()?;
    assert_eq!(
        err_second.errors, err_first.errors,
        "failing check must never be cached as clean"
    );

    Ok(())
}
