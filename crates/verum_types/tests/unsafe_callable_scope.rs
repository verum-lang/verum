#[allow(dead_code)]
#[path = "support/callable_diagnostics.rs"]
mod callable_diagnostics;

use callable_diagnostics::errors;

const PROVIDER: &str = r#"
    type Handle is { value: Int };
    unsafe fn raw(value: Int) -> Int { value }
    implement Handle {
        unsafe fn build(value: Int) -> Handle { Handle { value } }
        unsafe fn read(&self) -> Int { self.value }
    }
    type Read is protocol { unsafe fn read(&self) -> Int; unsafe fn initial() -> Int; };
"#;

#[test]
fn selected_unsafe_callables_require_permission_at_the_use() {
    for client in [
        "fn test() -> Int { raw(73) }",
        "fn test() -> Int { let f: fn(Int) -> Int = raw; f(73) }",
        "fn test() -> Handle { Handle.build(73) }",
        "fn test(h: &Handle) -> Int { h.read() }",
        "fn test(h: &Handle) -> Int { let f = h.read; f() }",
        "fn test<R: Read>(h: &R) -> Int { h.read() }",
        "fn test<R: Read>() -> Int { R.initial() }",
        "unsafe fn test() -> Int { let f = || raw(73); f() }",
        "fn test() -> Int { let _first = unsafe { raw(0) }; raw(73) }",
    ] {
        let diagnostics = errors(&format!("{PROVIDER}\n{client}"));
        assert!(diagnostics.iter().any(|diagnostic| diagnostic.contains("requires an unsafe block")),
            "{client}: {diagnostics:?}");
    }
}

#[test]
fn unsafe_functions_and_explicit_blocks_grant_permission() {
    for client in [
        "unsafe fn test() -> Int { raw(73) }",
        "fn test() -> Int { unsafe { Handle.build(73).read() } }",
        "fn test<R: Read>(h: &R) -> Int { unsafe { h.read() + R.initial() } }",
        "fn test() -> Int { let f = || unsafe { raw(73) }; f() }",
        "fn test() -> Int { let raw = |value: Int| value; raw(73) }",
    ] {
        let diagnostics = errors(&format!("{PROVIDER}\n{client}"));
        assert!(diagnostics.is_empty(), "{client}: {diagnostics:?}");
    }
}
