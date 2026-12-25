//! A path dependency consumed from another workspace loses our root Cargo patch.
//! Also reject z3-sys falling back to system detection on conflicting features.
fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    for (key, expected) in [
        ("DEP_Z3_VERUM_NATIVE_VERSION", "5.5.0.0"),
        ("DEP_Z3_VERSION_MAJOR", "5"),
        ("DEP_Z3_VERSION_MINOR", "5"),
        ("DEP_Z3_VERSION_PATCH", "0"),
    ] {
        let actual = std::env::var(key).ok();
        assert_eq!(
            actual.as_deref(),
            Some(expected),
            "Expected pinned Z3 5.5.0.0 ({key}). Check the workspace [patch.crates-io] \
             for z3-src, the z3-sys feature set and Z3_SYS_Z3_VERSION"
        );
    }
}
