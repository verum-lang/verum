use serde_json::{Value, json};
use std::{
    io::{BufRead, BufReader, Read, Write},
    net::TcpStream,
    process::{Child, Command, Stdio},
    time::Duration,
};

struct Server(Child);
impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

#[test]
fn standalone_server_analyzes_without_cargos_stack_environment() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(
        root.path().join("helper.vr"),
        "public fn answer() -> Int { 42 }",
    )
    .unwrap();
    let mut server = Server(
        Command::new(env!("CARGO_BIN_EXE_verum-studio"))
            .arg("--workspace")
            .arg(root.path())
            .env_remove("RUST_MIN_STACK")
            .stdout(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let mut output = BufReader::new(server.0.stdout.take().unwrap());
    let mut line = String::new();
    output.read_line(&mut line).unwrap();
    let url = line.trim().strip_prefix("Verum Studio: http://").unwrap();
    let (host, token) = url.split_once("/#").unwrap();
    let request = |source: &str| {
        json!({
            "method":"language.request", "params":{"path":"module.vr", "source": source}
        })
    };
    let initial = request(
        "mount helper.{answer};\ncontext Logger { fn log(message: Text); }\nfn report(value: Int) using [Logger] { print(value); }\nfn result() -> Int { answer() }",
    );

    let (status, denied) = post(host, None, &initial);
    assert_eq!(status, 403);
    assert!(denied["error"].is_string() && denied.get("result").is_none());

    let (status, body) = post(host, Some(token), &initial);
    assert_eq!(status, 200);
    assert!(body.get("error").is_none(), "{body}");
    assert_eq!(body["result"]["result"]["parsed"], true);
    assert_eq!(body["result"]["result"]["bindings"][0]["name"], "answer");
    assert!(
        body["result"]["result"]["project_revision"]
            .as_str()
            .is_some_and(|revision| revision.len() == 64)
    );
    assert_eq!(body["result"]["result"]["diagnostics"], json!([]));
    assert_eq!(
        body["result"]["result"]["declarations"][1]["requirements"][0]["source"],
        "Logger"
    );

    // Exercise the actual hover protocol that the browser renders. The DOM
    // tests also cover the diagnostic-bearing Markdown reported by the user.
    let hover_source = "type Source is { value: Int };";
    let (status, hover) = post(host, Some(token), &json!({
        "method": "language.request",
        "params": {
            "path": "hover.vr", "source": hover_source,
            "method": "textDocument/hover",
            "position": {"line": 0, "character": hover_source.find("Source").unwrap()}
        }
    }));
    assert_eq!(status, 200);
    let contents = &hover["result"]["result"]["contents"];
    assert_eq!(contents["kind"], "markdown", "{hover}");
    let markdown = contents["value"].as_str().unwrap();
    assert!(markdown.contains("```verum"), "{markdown}");
    assert!(markdown.contains("Source") && markdown.contains("value"), "{markdown}");

    // Verify the executable serves the rebuilt UI, rather than an older bundle.
    for (path, expected) in [
        ("/", include_bytes!("../ui/dist/index.html").as_slice()),
        ("/app.js", include_bytes!("../ui/dist/app.js").as_slice()),
        ("/app.css", include_bytes!("../ui/dist/app.css").as_slice()),
        (
            "/licenses.txt",
            include_bytes!("../ui/dist/licenses.txt").as_slice(),
        ),
        (
            "/fonts/GolosText.woff2",
            include_bytes!("../ui/fonts/GolosText.woff2").as_slice(),
        ),
        (
            "/fonts/Manrope.woff2",
            include_bytes!("../ui/fonts/Manrope.woff2").as_slice(),
        ),
        (
            "/fonts/JetBrainsMono-Regular.woff2",
            include_bytes!("../ui/fonts/JetBrainsMono-Regular.woff2").as_slice(),
        ),
    ] {
        let mut stream = TcpStream::connect(host).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(30)))
            .unwrap();
        write!(
            stream,
            "GET {path} HTTP/1.1\r\nHost: {host}\r\nConnection: close\r\n\r\n"
        )
        .unwrap();
        let mut reader = BufReader::new(stream);
        let mut header = verum_common::Text::new();
        for line in reader.by_ref().lines() {
            let line = line.unwrap();
            if line.is_empty() {
                break;
            }
            header.push_str(&line);
            header.push('\n');
        }
        assert_eq!(
            header.as_str().split_whitespace().nth(1),
            Some("200"),
            "{path}"
        );
        if path.ends_with(".woff2") {
            assert!(
                header
                    .to_ascii_lowercase()
                    .contains("content-type: font/woff2"),
                "{path}"
            );
        }
        assert!(
            reader
                .bytes()
                .map(Result::unwrap)
                .eq(expected.iter().copied()),
            "packaged asset {path}"
        );
    }

    let mut previous_revision = body["result"]["result"]["project_revision"].clone();
    for (source, expected_codes) in [
        (
            "type affine Parcel is {value: Int};\n\
          fn accept(f: fn(Parcel) -> (Parcel, Parcel)) {}\n\
          fn bad() {accept(|item| (item, item));}",
            vec!["E310"],
        ),
        (
            "type affine Parcel is {value: Int};\n\
          fn need(value: Int) {}\n\
          fn bad(original: Parcel) {need(true); (original, original);}",
            vec!["E310", "E400"],
        ),
        (
            "fn valid() -> Int {let base = 10; let f: fn(Int) -> Int = |x| x + base; f(5)}",
            vec![],
        ),
        (
            // Empty format specs are legal and need no installed stdlib
            // methods. The colon still belongs to interpolation, not a sigma type.
            r#"fn valid(value: Int) -> Text { f"{value as Int:}" }"#,
            vec![],
        ),
        (
            r#"fn bad(value: Int) -> Int { f"{value as Int:}" }"#,
            vec!["E400"],
        ),
        (
            "context Gate {}\nfn needs() using [Gate] {}\n\
             fn bad() {{provide Gate = (); needs();} needs();}",
            vec!["E613"],
        ),
        (
            "context Gate {}\nfn needs() using [Gate] {}\n\
             fn bad() {provide Gate = () in {missing} needs();}",
            vec!["E100", "E613"],
        ),
        ("fn bad() {provide Missing = () in {}}", vec!["E605"]),
        (
            "context Gate {}\nfn needs() using [Gate] {}\n\
             fn valid() {provide Gate = (); {provide Gate = (); needs();} needs();}",
            vec![],
        ),
        (
            "context Gate {}\nfn needs() using [Gate] {}\n\
             fn bad() {provide Gate = (); fn hidden() {needs();} hidden();}",
            vec!["E613"],
        ),
        (
            "context Gate {}\nfn needs() using [Gate] {}\n\
             fn valid() {provide Gate = ();
                 fn nested() using [Gate] {needs();} nested(); needs();}",
            vec![],
        ),
        (
            "fn bad() -> Int {let value: Int = try {1} recover |hidden| {2}; hidden}",
            vec!["E100"],
        ),
        (
            "fn bad() {let value = try {1} recover {_ if 7 => 2, _ => 3};}",
            vec!["E400"],
        ),
        (
            "fn valid() -> Int {let hidden = 7;
                let value: Int = try {1} recover |hidden| {2}; hidden + value}",
            vec![],
        ),
        (
            "fn bad(value: Int) -> Int {match value {0 => 5, _ if false => 99}}",
            vec!["E0601"],
        ),
        (
            "fn bad(value: Bool) {let result = match value {true if false => 1, false => 0};}",
            vec!["E0601"],
        ),
        (
            "fn valid(value: Int) -> Int {match value {..0 => 1, 0.. => 2}}",
            vec![],
        ),
        (
            "fn bad(value: Int{it >= 0 && it <= 100}) -> Int {
                match value {_ if false => 99, 0 => 0, 50 => 1, 100 => 2}}",
            vec!["E0601"],
        ),
        (
            "fn valid(value: Int{it >= 0 && it <= 100}) -> Int {
                match value {0..=100 => 1}}",
            vec![],
        ),
    ] {
        let (status, reply) = post(host, Some(token), &request(source));
        assert_eq!(status, 200, "{reply}");
        let snapshot = &reply["result"]["result"];
        assert_eq!(snapshot["parsed"], true, "{reply}");
        assert_ne!(snapshot["project_revision"], previous_revision, "{reply}");
        previous_revision = snapshot["project_revision"].clone();
        let diagnostics = snapshot["diagnostics"].as_array().unwrap();
        if expected_codes.is_empty() {
            assert!(
                diagnostics.is_empty(),
                "corrected source retained diagnostics: {reply}"
            );
        } else {
            for code in expected_codes {
                assert!(diagnostics.iter().any(|diagnostic| diagnostic["code"] == code
                    && diagnostic["severity"] == 1), "missing {code}: {reply}");
            }
        }
    }

    let nested = |leaf: &str| format!("{}{leaf}{}", "Envelope<".repeat(20), ">".repeat(20));
    for (result_leaf, valid) in [("Int", true), ("Bool", false)] {
        let source = format!(
            "type Envelope<T> is {{value: T}};\n\
             fn keep(value: {}) -> {} {{value}}",
            nested("Int"),
            nested(result_leaf),
        );
        let (status, reply) = post(host, Some(token), &request(&source));
        assert_eq!(status, 200, "{reply}");
        let snapshot = &reply["result"]["result"];
        assert_eq!(snapshot["parsed"], true, "{reply}");
        let diagnostics = snapshot["diagnostics"].as_array().unwrap();
        if valid {
            assert!(diagnostics.is_empty(), "nested generic identity: {reply}");
        } else {
            assert!(
                diagnostics
                    .iter()
                    .any(|d| d["code"] == "E400" && d["severity"] == 1),
                "incompatible nested carriers must be refused: {reply}"
            );
        }
    }

    let source = concat!(
        "public type Witness<A> is { public value: A };\n",
        "public type Pack is { public carrier: Type, public witness: Witness<carrier> };\n",
        "implement Pack {\n",
        "    fn replace(&mut self, y: Pack) -> Pack { @intrinsic(\"replace\", self, y) }\n",
        "    fn inspect(&self, y: Pack) {}\n",
        "}\n",
        "fn forward<T>(s: &T) -> &T { s }\n",
        "fn edit(x: Pack, y: Pack) -> Pack {\n",
        "    let a = forward(&x); let alias = a;\n",
        "    /* 🧮 */ let w = alias.witness;\n",
        "    /* 🔬 λ */ x.replace(y);\n",
        "    Pack { carrier: x.carrier, witness: w }\n",
        "}\n",
    );
    // Distinguish discarding the old existential witness in the method
    // from invalidating a projected witness at its call site.
    let overwrite = source
        .replace(
            r#"-> Pack { @intrinsic("replace", self, y) }"#,
            "{ *self = y; }",
        )
        .replace("x.replace(y)", "x.inspect(y)");
    let (status, rejected) = post(host, Some(token), &request(&overwrite));
    assert_eq!(status, 200);
    let invalid = &rejected["result"]["result"];
    assert_eq!(invalid["parsed"], true, "{rejected}");
    assert!(
        invalid["diagnostics"].as_array().unwrap().iter().any(|d| {
            d["severity"] == 1
                && d["code"] == "E310"
                && d["range"]["start"]["line"] == 3
                && d["message"].as_str().is_some_and(|m| m.contains("cannot overwrite"))
        }),
        "missing rejection of implicit witness disposal: {invalid}"
    );

    let (status, stale) = post(host, Some(token), &request(source));
    assert_eq!(status, 200);
    let snapshot = &stale["result"]["result"];
    let diagnostics = snapshot["diagnostics"].as_array().unwrap();
    let diagnostic = diagnostics
        .iter()
        .find(|d| {
            d["severity"] == 1
                && d["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("cannot mutate a receiver"))
        })
        .unwrap_or_else(|| panic!("missing receiver diagnostic: {diagnostics:?}"));
    let range = |line: usize, token: &str| {
        let prefix = source
            .lines()
            .nth(line)
            .unwrap()
            .split_once(token)
            .unwrap()
            .0;
        let start = prefix.encode_utf16().count();
        json!({"start":{"line":line,"character":start},
               "end":{"line":line,"character":start + token.encode_utf16().count()}})
    };
    assert_eq!(diagnostic["range"], range(10, "replace"));
    let related = diagnostic["relatedInformation"].as_array().unwrap();
    assert_eq!(related.len(), 1);
    assert_eq!(related[0]["location"]["uri"], snapshot["uri"]);
    assert_eq!(related[0]["location"]["range"], range(9, "alias.witness"));

    let (status, repaired) = post(
        host,
        Some(token),
        &request(&source.replace("x.replace(y)", "x.inspect(y)")),
    );
    assert_eq!(status, 200);
    let updated = &repaired["result"]["result"];
    assert_eq!(updated["uri"], snapshot["uri"]);
    assert_eq!(updated["parsed"], true);
    assert_ne!(updated["source_hash"], snapshot["source_hash"]);
    assert_eq!(updated["diagnostics"], json!([]));
}

fn post(host: &str, token: Option<&str>, body: &Value) -> (u16, Value) {
    let mut stream = TcpStream::connect(host).unwrap();
    stream
        .set_read_timeout(Some(Duration::from_secs(30)))
        .unwrap();
    let body = body.to_string();
    write!(stream, "POST /api HTTP/1.1\r\nHost: {host}\r\n").unwrap();
    if let Some(token) = token {
        write!(stream, "Authorization: Bearer {token}\r\n").unwrap();
    }
    write!(
        stream,
        "Content-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    )
    .unwrap();
    let mut response = String::new();
    stream.read_to_string(&mut response).unwrap();
    let (header, body) = response.split_once("\r\n\r\n").unwrap_or_else(|| {
        panic!("Studio closed the connection during request: {body}; response: {response}")
    });
    let status = header.split_whitespace().nth(1).unwrap().parse().unwrap();
    (status, serde_json::from_str(body).unwrap())
}
