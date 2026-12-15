//! Compare all emitted VBC instruction bytes after two independent,
//! successful compilations and executions against the same archive.
#[path = "support/archive_client.rs"]
mod archive_client;

use std::{fs, io::Write, path::Path, process::Command, sync::Arc};
use verum_common::{List, Text};
use verum_vbc::interpreter::Interpreter;

/// Fixture A — record type, while loop, assert_eq.
///
/// Covers the original symptom matrix from commits 0723ad43 +
/// 82303f94: protocol default methods, type-name imports, stdlib
/// function lookups, generic monomorphisation around a small
/// composite record.
const FIXTURE_RECORD_LOOP: &str = r#"
module app;
mount core.prelude.*;
mount core.collections.list.{List};

public type Pair is { fst: Int64, snd: Text };

public fn make(n: Int64) -> Pair {
    Pair { fst: n, snd: "v".clone() }
}

public fn sum_first_n(n: Int64) -> Int64 {
    let mut i: Int64 = 0 as Int64;
    let mut acc: Int64 = 0 as Int64;
    while i < n {
        let p = make(i);
        acc = acc + p.fst;
        i = i + (1 as Int64);
    }
    acc
}

fn main() -> Int {
    let p = make(7 as Int64);
    assert_eq(p.fst, 7 as Int64);
    assert(p.snd == "v".clone());
    assert_eq(sum_first_n(5 as Int64), 10 as Int64);
    23
}
"#;

/// Fixture B — variant-constructor disambiguation (#76 family).
///
/// Two user-declared sum types each have a `V4` variant with
/// identical structure. Without deterministic codegen, the simple
/// name `V4` can collapse onto whichever type registered first,
/// then `MakeVariant` flows the wrong tag through to runtime
/// pattern matching → "field index N OOB" or "Unknown variant
/// constructor 'V4'" — both stochastic across runs.
const FIXTURE_VARIANT_DISAMBIG: &str = r#"
module app;
mount core.prelude.*;

public type Inner is { p: Int64 };

public type Net is V4(Inner) | V6(Int64);
public type Mac is V4(Inner) | V8(Int64);

public fn net_port(n: Net) -> Int64 {
    match n {
        V4(i) => i.p,
        V6(p) => p,
    }
}

public fn mac_port(m: Mac) -> Int64 {
    match m {
        V4(i) => i.p,
        V8(p) => p,
    }
}

fn main() -> Int {
    let n: Net = V4(Inner { p: 80 as Int64 });
    let m: Mac = V4(Inner { p: 22 as Int64 });
    assert_eq(net_port(n), 80 as Int64);
    assert_eq(mac_port(m), 22 as Int64);
    23
}
"#;

/// Fixture C — stdlib method dispatch (#79 family).
///
/// Multiple stdlib carrier types (Result, Maybe, …) all expose a
/// method named `unwrap` with different panic-on-nothing semantics.
/// The dispatcher must route by receiver type, not by first-
/// registered candidate. Pre-determinism-fix, repeated runs would
/// sometimes resolve the wrong `unwrap` and either silently corrupt
/// the value or panic with the wrong message.
const FIXTURE_METHOD_DISPATCH: &str = r#"
module app;
mount core.prelude.*;
mount core.base.maybe.{Maybe};
mount core.base.result.{Result};

public fn double_some(x: Int64) -> Int64 {
    let m: Maybe<Int64> = Some(x);
    m.unwrap() + m.unwrap()
}

public fn triple_ok(x: Int64) -> Int64 {
    let r: Result<Int64, Int64> = Ok(x);
    r.unwrap() + r.unwrap() + r.unwrap()
}

fn main() -> Int {
    assert_eq(double_some(5 as Int64), 10 as Int64);
    assert_eq(triple_ok(7 as Int64), 21 as Int64);
    23
}
"#;

/// Fixture D — generic monomorphisation across two carriers.
///
/// `List<Pair>` inside a `Maybe<...>` exercises two layers of
/// generic specialisation in the codegen. Historical
/// non-determinism in mono-key ordering (HashMap iteration) would
/// produce different per-instantiation FunctionIds across runs,
/// later misresolving when the list iterator dispatched on the
/// inner pair's `.fst` field.
const FIXTURE_GENERIC_MONO: &str = r#"
module app;
mount core.prelude.*;
mount core.base.maybe.{Maybe};
mount core.collections.list.{List};

public type Cell is { fst: Int64, snd: Int64 };

public fn build(n: Int64) -> Maybe<List<Cell>> {
    let mut xs: List<Cell> = List.new();
    let mut i: Int64 = 0 as Int64;
    while i < n {
        xs.push(Cell { fst: i, snd: i + (1 as Int64) });
        i = i + (1 as Int64);
    }
    Some(xs)
}

public fn sum_first(xs_opt: Maybe<List<Cell>>) -> Int64 {
    match xs_opt {
        Some(xs) => {
            let mut s: Int64 = 0 as Int64;
            let mut i: Int64 = 0 as Int64;
            let n = xs.len();
            while i < n {
                s = s + xs[i].fst;
                i = i + (1 as Int64);
            }
            s
        },
        None => -1 as Int64,
    }
}

fn main() -> Int {
    let m = build(4 as Int64);
    // Sum of fst over Cells {0,1,2,3} = 0+1+2+3 = 6.
    assert_eq(sum_first(m), 6 as Int64);
    23
}
"#;

/// All fixtures the determinism contract pins. Each is run in two
/// separate vtest subprocesses with a wiped disk-cache; the
/// (exit_code, stderr) tuple must match across runs.

// Each process allocates fresh symbol tables. A failing compiler, empty
// result or invalid program cannot serve as a reference for the next run.
const CHILD: &str = "VERUM_TEST_EMIT_TO";

fn emit_and_execute(source: &str, path: &Path) {
    let module = archive_client::compile_from_archive(source);
    let main = module
        .find_function_by_name("app.main")
        .expect("client entry");
    assert!(module.get_function(main).unwrap().bytecode_length > 0);
    let module = Arc::new(module);
    let mut vm = Interpreter::try_new_validated(Arc::clone(&module)).unwrap();
    vm.run_global_ctors().unwrap();
    let answer = vm.execute_function(main).expect("client assertions");
    assert_eq!(answer.try_as_i64(), Some(23));
    fs::File::create_new(path)
        .unwrap()
        .write_all(&module.bytecode)
        .unwrap();
}

fn run_once(case: &str) -> List<u8> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("client.bytecode");
    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", case, "--test-threads=1", "--nocapture"])
        .env(CHILD, &path)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{case} failed ({})\n{}\n{}",
        output.status,
        Text::from_utf8_lossy(&output.stdout),
        Text::from_utf8_lossy(&output.stderr)
    );
    fs::read(path)
        .expect("the selected child must emit its own bytecode")
        .into()
}

fn difference(a: &[u8], b: &[u8]) -> Option<usize> {
    if a.is_empty() || b.is_empty() {
        return Some(0);
    }
    a.iter()
        .zip(b)
        .position(|(x, y)| x != y)
        .or_else(|| (a.len() != b.len()).then_some(a.len().min(b.len())))
}

fn run_determinism_contract(case: &str, source: &str) {
    if let Some(path) = std::env::var_os(CHILD) {
        emit_and_execute(source, Path::new(&path));
        return;
    }
    let first = run_once(case);
    let second = run_once(case);
    if let Some(offset) = difference(&first, &second) {
        panic!(
            "{case} has differing or missing bytecode at {offset} (lengths {} and {}): {:?} vs {:?}",
            first.len(),
            second.len(),
            first.get(offset),
            second.get(offset)
        );
    }
}

#[test]
fn comparison_rejects_empty_truncated_and_mutated_emissions() {
    assert_eq!(difference(&[], &[]), Some(0));
    assert_eq!(difference(&[1, 2], &[1]), Some(1));
    assert_eq!(difference(&[1], &[1, 2]), Some(1));
    assert_eq!(difference(&[1, 2, 3], &[1, 9, 3]), Some(1));
    assert_eq!(difference(&[1, 2, 3], &[1, 2, 3]), None);
}

#[test]
fn vbc_record_loop_is_deterministic() {
    run_determinism_contract("vbc_record_loop_is_deterministic", FIXTURE_RECORD_LOOP);
}

#[test]
fn vbc_variant_disambig_is_deterministic() {
    run_determinism_contract(
        "vbc_variant_disambig_is_deterministic",
        FIXTURE_VARIANT_DISAMBIG,
    );
}

#[test]
fn vbc_method_dispatch_is_deterministic() {
    run_determinism_contract(
        "vbc_method_dispatch_is_deterministic",
        FIXTURE_METHOD_DISPATCH,
    );
}

#[test]
fn vbc_generic_mono_is_deterministic() {
    run_determinism_contract("vbc_generic_mono_is_deterministic", FIXTURE_GENERIC_MONO);
}
