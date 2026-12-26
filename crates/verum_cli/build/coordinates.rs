//! Compile the literal arms of coord_for_framework into the host audit.
//! The table is a small data language. Reject edits outside that language
//! rather than skipping a declaration or passing source text through to rustc.
use std::{collections::BTreeSet, env, fmt::Write, fs, path::PathBuf};

fn ordinal(text: &str) -> Option<(u32, u32)> {
    let (kind, value) = text.strip_suffix(')')?.split_once('(')?;
    match (kind, value) {
        ("ord_zero", "") => Some((0, 0)),
        ("ord_omega", "") => Some((1, 0)),
        ("ord_finite", n) => Some((0, n.parse().ok()?)),
        ("ord_omega_plus", n) => Some((1, n.parse().ok()?)),
        _ => None,
    }
}

pub fn emit() {
    const INPUT: &str = "../../core/theory_interop/coord.vr";
    const REGISTRY: &str = "../../core/math/frameworks/registry.vr";
    println!("cargo:rerun-if-changed={INPUT}");
    println!("cargo:rerun-if-changed={REGISTRY}");
    let source = fs::read_to_string(INPUT).expect("read MSFS coordinate catalogue");
    let (_, body) = source
        .split_once("fn coord_for_framework(")
        .expect("coordinate function");
    let (_, arms) = body
        .split_once("match &framework {")
        .expect("coordinate catalogue");
    let (arms, _) = arms.split_once("};").expect("end of coordinate catalogue");
    let mut seen = BTreeSet::new();
    let mut default_seen = false;
    let mut code = String::from("match framework_name {\n");
    for raw in arms.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with("//") {
            continue;
        }
        assert!(!default_seen, "coordinate after default: {line}");
        let (key, arm) = line
            .strip_suffix(',')
            .and_then(|s| s.split_once("=>"))
            .unwrap_or_else(|| panic!("expected a literal coordinate declaration: {line}"));
        let (key, arm) = (key.trim(), arm.trim());
        if key == "_" {
            assert_eq!(arm, "Unregistered");
            default_seen = true;
            continue;
        }
        let name = key
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .expect("literal framework name");
        assert!(
            !name.is_empty()
                && name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b)),
            "invalid name {key}"
        );
        assert!(seen.insert(name), "duplicate coordinate {key}");
        assert_eq!(
            arm == "MetaClassifier",
            name == "diakrisis",
            "wrong classifier for {name}"
        );
        if arm == "MetaClassifier" {
            writeln!(code, "{name:?} => Coordinate::MetaClassifier,").unwrap();
            continue;
        }
        let (ord, tau) = arm
            .strip_prefix("Catalogue(")
            .and_then(|s| s.strip_suffix(')'))
            .and_then(|s| s.split_once(','))
            .unwrap_or_else(|| panic!("invalid coordinate: {line}"));
        let (c, n) = ordinal(ord.trim()).unwrap_or_else(|| panic!("invalid ordinal: {line}"));
        let t: bool = tau.trim().parse().expect("coordinate tau must be boolean");
        writeln!(code, "{name:?} => Coordinate::Catalogue(CliOrdinal {{ omega_coeff: {c}, finite_offset: {n} }}, {t}),").unwrap();
    }
    assert!(
        !seen.is_empty() && default_seen,
        "incomplete coordinate catalogue"
    );
    // Deleting a literal arm is otherwise indistinguishable from an
    // unregistered citation. The registry must enumerate the same keys.
    let registry = fs::read_to_string(REGISTRY).expect("read framework registry");
    let mut registered = BTreeSet::new();
    for row in registry.lines().map(str::trim) {
        if let Some(tail) = row.strip_prefix("coord_for_framework(Text.from(\"") {
            let name = tail.strip_suffix("\")),").expect("literal registry entry");
            assert!(registered.insert(name), "duplicate registry entry {name}");
        }
    }
    assert_eq!(
        seen, registered,
        "framework registry and coordinate catalogue disagree"
    );
    code.push_str("_ => Coordinate::Unregistered,\n}\n");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("coordinates.rs");
    fs::write(out, code).expect("write compiled coordinate catalogue");
}
