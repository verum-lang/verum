//! A project outside the checkout must be able to consume the embedded SDK.
use std::{fs, path::Path, process::Command};
use verum_common::Text;

const PARSER: &str = r#"
module totals.amounts;
mount core.base.iterator.Iterator;
mount core.base.result.Result;
mount core.collections.list.List;
mount core.text.text.Text;

public fn parse_amounts(row: &Text) -> Result<List<Int>, Int> {
    let columns = row.split(&",");
    let mut values: List<Int> = List.new();
    for column in columns.iter() {
        let token = column.trim();
        match token.parse_int() {
            Result.Ok(amount) => values.push(amount),
            Result.Err(_) => return Result.Err(values.len() + 1),
        }
    }
    Result.Ok(values)
}
"#;

const TOTAL: &str = r#"
module totals.balance;
mount core.base.iterator.Iterator;
mount core.base.result.Result;
mount core.collections.list.List;
mount core.text.text.Text;
mount totals.amounts.parse_amounts;

public fn compute_balance(row: &Text) -> Result<Int, Int> {
    let entries: List<Int> = parse_amounts(row)?;
    let mut sum = 0;
    for entry in entries.iter() { sum += *entry; }
    Result.Ok(sum)
}
"#;

const MAIN: &str = r#"
module totals.main;
mount core.base.result.Result;
mount totals.balance.compute_balance;

fn main() {
    match compute_balance(&"17, -30, 20") {
        Result.Ok(sum) => print(f"sum={sum}"),
        Result.Err(_) => panic("valid row rejected"),
    }
    match compute_balance(&"17, нет, 20") {
        Result.Err(column) => print(f"bad column={column}"),
        Result.Ok(_) => panic("invalid row accepted"),
    }
}
"#;

fn invoke(root: &Path, args: &[&str], success: bool) -> (Text, Text) {
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(root)
        .env("NO_COLOR", "1")
        .env_remove("VERUM_STDLIB_PATH")
        .env_remove("VERUM_CORE_DIR")
        .args(args)
        .output()
        .expect("run the CLI");
    let out = Text::from_utf8_lossy(&output.stdout);
    let err = Text::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.success(), success, "{args:?}\n{out}\n{err}");
    (out, err)
}

#[test]
fn archived_context_provider_resolves_list_in_the_declaring_file() {
    // The client deliberately shadows List. The provider uses the actual
    // collection through a local alias, while Random.bytes uses its own mount.
    let source = r#"
module probe.context_scope;
mount core.collections.list.List as Sequence;
mount core.context.random.Random;

type List<T> is { first: T };
type Source is { data: Sequence<Byte> };

implement Source {
    public fn int(&self, max: Int) -> Int { 0 }
    public fn int_range(&self, min: Int, max: Int) -> Int { min }
    public fn float(&self) -> Float { 0.5 }
    public fn bool(&self) -> Bool { true }
    public fn bytes(&self, count: Int) -> Sequence<Byte> { self.data }
}

fn install(provider: Source) { provide Random = provider; }
fn main() -> Int { 0 }
"#;
    for (output, expected_error) in [
        ("Sequence<Byte>", None),
        ("List<Byte>", Some("probe.context_scope.List<Byte>")),
        ("Sequence<Bool>", Some("core.collections.list.List<Bool>")),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let root = directory.path();
        fs::write(root.join("entry.vr"), source.replace("Sequence<Byte>", output)).unwrap();
        let (_, err) = invoke(root, &["check", "entry.vr"], expected_error.is_none());
        if let Some(actual) = expected_error {
            assert!(err.contains("error<E400>"), "{err}");
            assert!(err.contains("core.collections.list.List<Byte>"), "{err}");
            assert!(err.contains(actual), "{err}");
            assert!(!err.contains("error<E101>"), "{err}");
        }
    }
}

#[test]
fn check_and_run_project_with_nested_results_from_the_embedded_library() {
    let project = tempfile::tempdir().unwrap();
    let root = project.path();
    let src = root.join("src");
    fs::create_dir(&src).unwrap();
    fs::write(
        root.join("verum.toml"),
        "[cog]\nname = \"totals\"\nversion = \"0.1.0\"\nedition = \"2026\"\n",
    )
    .unwrap();
    fs::write(src.join("main.vr"), MAIN).unwrap();
    fs::write(src.join("amounts.vr"), PARSER).unwrap();
    fs::write(src.join("balance.vr"), TOTAL).unwrap();
    invoke(root, &["check"], true);
    let (out, _) = invoke(root, &["run", "--tier", "interpret"], true);
    assert_eq!(out.trim().replace("\r\n", "\n"), "sum=7\nbad column=2");

    // Keep the project and any local caches. A wrong payload must still fail
    // on the next invocation even though the previous check succeeded.
    fs::write(
        src.join("balance.vr"),
        TOTAL.replace("Result.Ok(sum)", "Result.Ok(true)"),
    )
    .unwrap();
    let (out, err) = invoke(root, &["check"], false);
    let diagnostic = format!("{out}\n{err}");
    assert!(
        diagnostic.contains("Bool") && diagnostic.contains("Int"),
        "{diagnostic}"
    );
    assert_eq!(
        diagnostic
            .matches(verum_diagnostics::compilation_failure_summary(1).as_str())
            .count(),
        1,
        "{diagnostic}"
    );
}

#[test]
fn unavailable_script_calls_show_the_selection_before_execution() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("diagnostic.vr"),
        "#!/usr/bin/env verum\n@stub_runtime(TEST_ONLY_NO_PROVIDER) fn display_code(id: Int) -> Int { panic(\"test only\") }\n\
         println(\"до\");\n\tprintln(\"Ж漢👩‍💻\"); display_code(\n    1\n);\n",
    )
    .unwrap();
    for args in [
        &["diagnostic.vr"][..],
        &["run", "--interp", "diagnostic.vr"],
        &["check", "--script", "diagnostic.vr"],
    ] {
        let (out, err) = invoke(root, args, false);
        assert!(out.is_empty(), "{args:?}: {out}");
        assert_eq!(err.matches("error<E434>").count(), 1, "{err}");
        for needle in [
            "TEST_ONLY_NO_PROVIDER",
            "diagnostic.vr:4:20",
            "display_code(",
            "alternative",
        ] {
            assert!(err.contains(needle), "{args:?}: {err}");
        }
        let marker = err.as_str().lines().find(|line| line.contains('^')).unwrap();
        assert_eq!(marker, format!("  │ {}{}", " ".repeat(22), "^".repeat(13)));
    }
    fs::write(
        root.join("positive.vr"),
        "#!/usr/bin/env verum\nmount core.math.internal.{disassemble_function, instruction_count};\n\
         let disassemble_function = |n: Int| n;\nlet count = instruction_count();\n\
         println(disassemble_function(42));\n",
    ).unwrap();
    invoke(root, &["check", "--script", "positive.vr"], true);
    let (out, _) = invoke(root, &["positive.vr"], true);
    assert_eq!(out.trim(), "42");
}

#[test]
fn single_file_check_reports_only_the_requested_phase_and_each_failure_site() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("entry.vr"), "fn main() { print(42); }\n").unwrap();
    for (args, phase, absent) in [
        (&["check", "entry.vr"][..], "Checking", "Parsing"),
        (&["check", "entry.vr", "--parse-only"][..], "Parsing", "Checking"),
    ] {
        let (_, err) = invoke(root, args, true);
        assert_eq!(err.matches(phase).count(), 1, "{err}");
        assert!(!err.contains(absent), "{err}");
    }
    fs::write(
        root.join("entry.vr"),
        "fn main() {\n    let x: Bool = 42;\n    let y: Bool = 43;\n    print(x); print(y);\n}\n",
    ).unwrap();
    let (_, err) = invoke(root, &["check", "entry.vr"], false);
    assert_eq!(err.matches("Checking").count(), 1, "{err}");
    assert_eq!(err.matches("error<E400>").count(), 2, "{err}");
    assert!(err.contains("entry.vr:2:19") && err.contains("entry.vr:3:19"), "{err}");
    assert_eq!(
        err.matches(verum_diagnostics::compilation_failure_summary(2).as_str())
            .count(),
        1,
        "{err}"
    );
}

#[test]
fn weft_overload_delivers_the_exact_response_and_eof() {
    let source = include_str!("../../verum_compiler/tests/fixtures/weft_overload.vr");
    let manifest = r#"[cog]
name = "weftcase"
version = "0.1.0"
[language]
profile = "application"
[dependencies]
stdlib = "0.1"
[build]
incremental = false
"#;

    // An incorrect status, a shorter reference and a missing final byte
    // must all be observed by the client, even when the prefix matches.
    for mutation in [
        None,
        Some(("HTTP/1.1 503", "HTTP/1.1 502")),
        Some((r"overloaded\n", "overloaded")),
        Some((r"overloaded\n", r"overloaded\n!")),
    ] {
        let project = tempfile::tempdir().unwrap();
        let root = project.path();
        fs::create_dir(root.join("src")).unwrap();
        fs::write(root.join("verum.toml"), manifest).unwrap();
        let entry = root.join("src/main.vr");
        if let Some((from, to)) = mutation {
            assert_eq!(source.matches(from).count(), 1);
            fs::write(entry, source.replace(from, to)).unwrap();
        } else {
            fs::write(entry, source).unwrap();
        }
        invoke(root, &["check"], true);
        let (out, err) = invoke(root, &["run", "--tier", "interpret"], mutation.is_none());
        if mutation.is_none() {
            assert_eq!(out.trim(), "response + EOF", "{err}");
        } else {
            assert!(err.contains("Assertion failed"), "{out}\n{err}");
            assert!(!out.contains("response + EOF"), "{out}");
        }
    }
}

#[test]
fn write_future_application_client_checks_and_runs_while_borrowing_futures_still_fail_e312() {
    let manifest = r#"[cog]
name = "wfclient"
version = "0.1.0"
[language]
profile = "application"
[dependencies]
stdlib = "0.1"
[build]
incremental = false
"#;

    // Positive: application client awaiting owned WriteFuture<TcpStream>.
    let positive_source = r#"
mount core.async.io_protocols.WriteFuture;
mount core.net.addr.{Ipv4Addr, SocketAddr, SocketAddrV4};
mount core.net.tcp.{TcpListener, TcpStream};

async fn send_six() -> Int {
    let listener = TcpListener.bind(SocketAddr.V4(SocketAddrV4.new(Ipv4Addr.localhost(), 0))).unwrap();
    let mut client = TcpStream.connect(listener.local_addr().unwrap()).unwrap();
    let (server, _) = listener.accept_async().await.unwrap();
    let msg = "abcdef";
    let write: WriteFuture<TcpStream> = WriteFuture.new(server, msg.into_bytes());
    let count = write.await.unwrap();
    let mut got: List<Byte> = [];
    while got.len() < count {
        let mut chunk: List<Byte> = List.with_capacity(16);
        let n = client.read_async(&mut chunk).await.unwrap();
        assert(n > 0);
        for b in chunk { got.push(b); }
    }
    assert_eq(got.len(), 6);
    assert_eq(got[0], 'a' as Byte);
    assert_eq(got[5], 'f' as Byte);
    count
}

async fn main() {
    let count = send_six().await;
    print(f"wrote={count}");
}
"#;
    let project = tempfile::tempdir().unwrap();
    let root = project.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("verum.toml"), manifest).unwrap();
    fs::write(root.join("src/main.vr"), positive_source).unwrap();
    invoke(root, &["check"], true);
    let (out, err) = invoke(root, &["run", "--tier", "interpret"], true);
    assert_eq!(out.trim(), "wrote=6", "{err}");

    // Negative controls: ephemeral futures returning references (directly or
    // inside Result<&Int, StreamError>) MUST still be rejected with E312.
    for (label, negative_source) in [
        (
            "ephemeral_direct_ref",
            r#"
mount core.async.future.Future;
mount core.async.poll.Poll;
mount core.async.waker.Context;

type BadRefFuture is { value: Int };
implement Future for BadRefFuture {
    type Output = &Int;
    fn poll(&mut self, _cx: &mut Context) -> Poll<&Int> {
        Poll.Ready(&self.value)
    }
}

async fn escape() -> &Int {
    let f = BadRefFuture { value: 7 };
    f.await
}

fn main() {}
"#,
        ),
        (
            "ephemeral_result_ref",
            r#"
mount core.async.future.Future;
mount core.async.poll.Poll;
mount core.async.waker.Context;
mount core.io.protocols.StreamError;

type BadResultFuture is { value: Int };
implement Future for BadResultFuture {
    type Output = Result<&Int, StreamError>;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Result<&Int, StreamError>> {
        Poll.Ready(Result.Ok(&self.value))
    }
}

async fn escape() -> Result<&Int, StreamError> {
    let f = BadResultFuture { value: 7 };
    f.await
}

fn main() {}
"#,
        ),
    ] {
        let neg = tempfile::tempdir().unwrap();
        let neg_root = neg.path();
        fs::create_dir(neg_root.join("src")).unwrap();
        fs::write(neg_root.join("verum.toml"), manifest).unwrap();
        fs::write(neg_root.join("src/main.vr"), negative_source).unwrap();
        let (out, err) = invoke(neg_root, &["check"], false);
        let diag = format!("{out}\n{err}");
        assert!(
            diag.contains("E312"),
            "{label}: expected E312 rejection, got:\n{diag}"
        );
    }
}

#[test]
fn distant_manifest_does_not_shadow_archived_variant_in_standalone_source() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    let file = root.join("vcs/specs/core/math/entry.vr");
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(
        root.join("Verum.toml"),
        "[cog]\nname = \"other\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        &file,
        r#"
mount core.math.tensor.DType;

fn classify(value: DType) -> Bool { value is DType.F64 }
fn main() {
    assert(classify(DType.F64));
    assert(!classify(DType.F32));
}
"#,
    )
    .unwrap();
    for cwd in [root, file.parent().unwrap()] {
        invoke(cwd, &["run", "--interp", file.to_str().unwrap()], true);
    }
}
