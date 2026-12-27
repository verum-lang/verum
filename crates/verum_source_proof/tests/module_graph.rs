//! Boundary and integrity checks at the public, supervised module entry point.
#![cfg(unix)]

use serde_json::{Value, json};
use std::path::Path;
use verum_common::{List, Text};
use verum_proof::admission::ReplayOutcome::{self, Rejected, ResourceExhausted, Unsupported};
use verum_source_proof::{PROFILE, modules};

const ROOT: &str = "demo.test";
const GOAL: &str = "public theorem sink(T:Type,x:T):T proof=x;";
const LEMMA: &str = "public lemma feed(T:Type,x:T):T proof=x;";
const IMPORT: &str = "mount demo.foo.feed;";

fn file(name: &str, source: &str) -> Value {
    json!({"name":name, "source":source})
}

fn request(root: &str, files: &[Value]) -> Value {
    json!({
        "schema":modules::REQUEST_SCHEMA,
        "profile":PROFILE,
        "root":root,
        "modules":files,
    })
}

fn review(input: &Value) -> Result<modules::ModuleReview, modules::ModuleFailure> {
    let worker = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    modules::review(worker, &serde_json::to_vec(input).unwrap())
}

#[track_caller]
fn fails(input: Value, expected: ReplayOutcome, code: &str) {
    let failure = review(&input).expect_err("invalid graph was admitted");
    assert_eq!(failure.outcome, expected, "{:?}", failure.diagnostic);
    assert_eq!(failure.diagnostic.code, code, "{:?}", failure.diagnostic);
}

#[test]
fn a_request_cannot_supply_extra_authority_or_select_an_unknown_profile() {
    let input = request(ROOT, &[file(ROOT, GOAL)]);
    for key in ["schema", "profile"] {
        let mut changed = input.clone();
        changed[key] = json!("other/2");
        fails(changed, Unsupported, "unsupported_module_profile");
    }
    for bad in [
        json!({"source":GOAL}),
        json!({"name":ROOT}),
        json!({"name":ROOT,"source":GOAL,"accepted":true}),
    ] {
        fails(request(ROOT, &[bad]), Rejected, "invalid_module_request");
    }
    let mut forged = input;
    forged["axioms"] = json!(["sink"]);
    fails(forged, Rejected, "invalid_module_request");
}

#[test]
fn module_names_are_complete_bounded_paths_not_filesystem_lookups() {
    for bad in [
        "",
        ".demo",
        "demo.",
        "demo..test",
        "demo._",
        "demo.2name",
        "../demo",
        "demo/test",
        "demo\\test",
        "demo.λ",
        "demo.\0",
        "demo.cog",
        "self",
        "super",
        "crate.old",
        &"x".repeat(257),
        &("a.".repeat(16) + "b"),
    ] {
        fails(
            request(bad, &[file(bad, GOAL)]),
            Rejected,
            "invalid_module_name",
        );
    }
    fails(
        request(".bad", &[file(ROOT, GOAL)]),
        Rejected,
        "invalid_module_name",
    );
    fails(
        request(ROOT, &[file(ROOT, GOAL), file("bad.", LEMMA)]),
        Rejected,
        "invalid_module_name",
    );
    fails(request(ROOT, &[]), Rejected, "missing_module");
    fails(
        request(ROOT, &[file("demo.foo", LEMMA)]),
        Rejected,
        "missing_module",
    );
    fails(
        request(ROOT, &[file(ROOT, GOAL), file(ROOT, LEMMA)]),
        Rejected,
        "duplicate_module",
    );
    for name in ["x".repeat(256), "a.".repeat(15) + "b"] {
        let valid = review(&request(&name, &[file(&name, GOAL)])).unwrap();
        assert_eq!(valid.goal.root.as_str(), name);
    }
}

#[test]
fn every_source_has_exactly_one_exported_proof_and_no_ambient_environment() {
    for (source, outcome, code) in [
        ("mount demo.foo.feed as ;", Rejected, "source_parse_error"),
        (
            "mount demo.foo.feed as x as y;",
            Rejected,
            "source_parse_error",
        ),
        ("// a comment only", Rejected, "missing_declaration"),
        (
            &format!("{GOAL} {LEMMA}"),
            Rejected,
            "ambiguous_declaration",
        ),
        (
            "theorem sink(T:Type,x:T):T proof=x;",
            Unsupported,
            "unsupported_visibility",
        ),
        (
            "public(cog) theorem sink(T:Type,x:T):T proof=x;",
            Unsupported,
            "unsupported_visibility",
        ),
        (
            &format!("@inline {GOAL}"),
            Unsupported,
            "unsupported_attributes",
        ),
        (
            &format!("@inline {IMPORT} {GOAL}"),
            Unsupported,
            "unsupported_attributes",
        ),
        (
            "public theorem sink(T:Type,@inline x:T):T proof=x;",
            Unsupported,
            "unsupported_attributes",
        ),
        (
            "public theorem sink(T:Type,x:T):T;",
            Unsupported,
            "unsupported_module_item",
        ),
        (
            "public proof sink(T:Type,x:T):T proof=x;",
            Unsupported,
            "unsupported_module_item",
        ),
        (
            &format!("axiom fake(T:Type,x:T) ensures x == x; {GOAL}"),
            Unsupported,
            "unsupported_module_item",
        ),
        (
            &format!("{GOAL} fn f()->Bool {{ true }}"),
            Unsupported,
            "unsupported_module_item",
        ),
    ] {
        fails(request(ROOT, &[file(ROOT, source)]), outcome, code);
    }
}

#[test]
fn only_private_explicit_symbol_mounts_before_the_proof_are_allowed() {
    for directive in [
        "mount demo.foo.*;",
        "mount demo.foo.{feed};",
        "mount ./foo.vr;",
        "mount .demo.foo.feed;",
        "mount self.foo.feed;",
        "mount super.foo.feed;",
        "mount cog.foo.feed;",
        "mount feed;",
        "public mount demo.foo.feed;",
        "link demo.foo.feed;",
        "mount demo.foo.feed as _;",
    ] {
        let root = file(ROOT, &format!("{directive} {GOAL}"));
        fails(
            request(ROOT, &[root, file("demo.foo", LEMMA)]),
            Unsupported,
            "unsupported_mount",
        );
    }
    let late = file(ROOT, &format!("{GOAL} {IMPORT}"));
    fails(
        request(ROOT, &[late, file("demo.foo", LEMMA)]),
        Unsupported,
        "unsupported_mount",
    );
}

#[test]
fn aliases_do_not_retarget_declarations_or_make_duplicate_edges_distinct() {
    for (mounts, code) in [
        ("mount demo.foo.absent as feed;", "missing_symbol"),
        ("mount demo.Foo.feed;", "missing_module"),
        (
            "mount demo.foo.feed; mount demo.foo.feed as again;",
            "duplicate_import",
        ),
        ("mount demo.foo.feed as sink;", "import_collision"),
        (
            "mount demo.foo.feed as entry; mount demo.bar.feed as entry;",
            "import_collision",
        ),
    ] {
        let mut files = List::from(vec![
            file(ROOT, &format!("{mounts} {GOAL}")),
            file("demo.foo", LEMMA),
        ]);
        if mounts.contains("demo.bar") {
            files.push(file("demo.bar", LEMMA));
        }
        fails(request(ROOT, files.as_slice()), Rejected, code);
    }
}

#[test]
fn distinct_aliases_resolve_equal_leaf_names_without_binding_an_implicit_original() {
    let source = "mount demo.foo.feed as left_id;
        mount demo.bar.feed as right_id;
        public theorem sink(T:Type,x:T):T proof=left_id(T,right_id(T,x));";
    let bundle = |source: &str| {
        request(
            ROOT,
            &[
                file(ROOT, source),
                file("demo.foo", LEMMA),
                file("demo.bar", LEMMA),
            ],
        )
    };
    let valid = review(&bundle(source)).unwrap();
    let edges = &valid.goal.nodes.last().unwrap().imports;
    assert_eq!(edges.len(), 2);
    for (edge, (alias, module)) in edges
        .iter()
        .zip([("left_id", "demo.foo"), ("right_id", "demo.bar")])
    {
        assert_eq!(edge.alias.as_str(), alias);
        assert_eq!(edge.module.as_str(), module);
        assert_eq!(edge.declaration.as_str(), "feed");
    }
    for mutation in [
        source.replace("right_id(T,x)", "feed(T,x)"),
        source.replace("right_id(T,x)", "x"),
        source.replace("left_id", "x"),
    ] {
        fails(bundle(&mutation), Rejected, "unbound_or_duplicate_binder");
    }
    fails(
        bundle(&source.replace("left_id", "Path")),
        Unsupported,
        "unsupported_source_construct",
    );
}

#[test]
fn the_exact_transitive_closure_must_be_present_and_acyclic() {
    let root = file(ROOT, &format!("{IMPORT} {GOAL}"));
    let middle = file("demo.foo", &format!("mount demo.bar.tail; {LEMMA}"));
    fails(
        request(ROOT, &[root.clone(), middle.clone()]),
        Rejected,
        "missing_module",
    );
    let cycle = file(
        "demo.bar",
        "mount demo.foo.feed; public theorem tail(T:Type,x:T):T proof=x;",
    );
    fails(
        request(ROOT, &[root, middle, cycle]),
        Rejected,
        "module_cycle",
    );
    let self_edge = file(ROOT, &format!("mount demo.test.sink as other; {GOAL}"));
    fails(request(ROOT, &[self_edge]), Rejected, "module_cycle");
    // Identical bytes in another file do not make it part of the closure.
    fails(
        request(ROOT, &[file(ROOT, GOAL), file("demo.unused", GOAL)]),
        Rejected,
        "unused_module",
    );
}

#[test]
fn byte_budgets_are_per_file_and_aggregate_and_include_whitespace() {
    const MAX: usize = 64 * 1024;
    let full = format!("{GOAL}{}", " ".repeat(MAX - GOAL.len()));
    assert_eq!(full.len(), MAX);
    review(&request(ROOT, &[file(ROOT, &full)])).unwrap();
    fails(
        request(ROOT, &[file(ROOT, &format!("{full} "))]),
        ResourceExhausted,
        "module_limit",
    );
    // A deliberately disconnected bundle reaches graph validation exactly
    // at the byte boundary. One additional byte must stop it before parsing.
    let mut files: List<_> = (0..4).map(|i| file(&format!("m{i}"), &full)).collect();
    fails(request("m0", files.as_slice()), Rejected, "unused_module");
    files.push(file("m4", " "));
    fails(
        request("m0", files.as_slice()),
        ResourceExhausted,
        "module_limit",
    );
}

fn dense_graph(count: usize) -> Value {
    let mut files = List::new();
    let mut remaining = count;
    for i in 0_usize..17 {
        let mut source = Text::new();
        for j in 0..i.min(remaining) {
            source.push_str(&format!("mount m{j}.feed as imported{j}; "));
            remaining -= 1;
        }
        source.push_str(LEMMA);
        files.push(file(&format!("m{i}"), source.as_str()));
    }
    assert_eq!(remaining, 0);
    request("m16", files.as_slice())
}

#[test]
fn no_proof_declaration_can_erase_a_variadic_marker() {
    for kind in ["theorem", "lemma", "corollary"] {
        let source = format!("public {kind} sink(T:Type,x:T,...):T proof=x;");
        fails(
            request(ROOT, &[file(ROOT, &source)]),
            Rejected,
            "source_parse_error",
        );
    }
}

#[test]
fn parser_depth_and_flat_telescope_limits_are_resource_outcomes() {
    let nested = |depth| {
        format!(
            "public theorem sink(T:Type,x:T):T proof={}x{};",
            "(".repeat(depth),
            ")".repeat(depth)
        )
    };
    review(&request(ROOT, &[file(ROOT, &nested(8))])).unwrap();
    fails(
        request(ROOT, &[file(ROOT, &nested(129))]),
        ResourceExhausted,
        "parser_limit",
    );

    let depth = verum_proof::admission::MAX_DEPTH;
    let mut params = Text::from("T:Type");
    for i in 0..depth {
        params.push_str(&format!(",x{i}:T"));
    }
    let wide = format!("public theorem sink({params}):T proof=x0;");
    fails(
        request(ROOT, &[file(ROOT, &wide)]),
        ResourceExhausted,
        "module_limit",
    );
    // A requirement is another binder even when the parameter list fits.
    let mixed = format!(
        "public theorem sink(T:Type,x:T) {} ensures T proof=x;",
        "requires T ".repeat(depth - 1)
    );
    fails(
        request(ROOT, &[file(ROOT, &mixed)]),
        ResourceExhausted,
        "module_limit",
    );
}

#[test]
fn module_and_edge_budgets_include_disconnected_inputs() {
    let mut files: List<_> = (0..32).map(|i| file(&format!("m{i}"), GOAL)).collect();
    fails(request("m0", files.as_slice()), Rejected, "unused_module");
    files.push(file("m32", GOAL));
    fails(
        request("m0", files.as_slice()),
        ResourceExhausted,
        "module_limit",
    );
    // m16 has edges only to a proper subset of the earlier modules.
    fails(dense_graph(128), Rejected, "unused_module");
    fails(dense_graph(129), ResourceExhausted, "module_limit");
}
