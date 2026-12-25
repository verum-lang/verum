//! Select compiler support by the requested target, independently of the host.
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use verum_codegen::link::NoLibcConfig;

#[test]
fn explicit_sdk_cannot_mix_runtime_versions_or_target_abis() {
    // Isolate the toolchain environment from the test harness and other tests.
    const PROBE: &str = "VERUM_TEST_COMPILER_RT_PREFIX";
    if let Some(prefix) = std::env::var_os(PROBE) {
        let root = PathBuf::from(prefix).join("lib/clang/23/lib");
        let locate = NoLibcConfig::compiler_rt_builtins_archive;
        assert_eq!(locate("aarch64-unknown-freebsd"), None);
        assert_eq!(locate("x86_64-apple-darwin"), None);
        assert_eq!(locate("x86_64-unknown-linux-gnu"), None);
        assert_eq!(locate("wasm32-unknown-unknown"), None);
        assert_eq!(locate("../aarch64-unknown-linux-gnu"), None);
        assert_eq!(
            locate("aarch64-unknown-linux-gnu"),
            Some(root.join("aarch64-unknown-linux-gnu/libclang_rt.builtins.a"))
        );
        assert_eq!(
            locate("aarch64-unknown-linux-musl"),
            Some(root.join("linux/libclang_rt.builtins-aarch64.a"))
        );
        assert_eq!(
            locate("x86_64-unknown-freebsd"),
            Some(root.join("freebsd/libclang_rt.builtins-x86_64.a"))
        );
        return;
    }

    let temp = tempfile::tempdir().unwrap();
    let prefix = temp.path().join("compiler SDK");
    for archive in [
        "stale/lib/darwin/libclang_rt.osx.a",
        "stale/lib/linux/libclang_rt.builtins-x86_64.a",
        "23/lib/linux/libclang_rt.builtins-aarch64.a",
        "23/lib/aarch64-unknown-linux-gnu/libclang_rt.builtins.a",
        "23/lib/freebsd/libclang_rt.builtins-x86_64.a",
    ] {
        let path = prefix.join("lib/clang").join(archive);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, b"test archive").unwrap();
    }
    let result = Command::new(std::env::current_exe().unwrap())
        .env(PROBE, &prefix)
        .env("VERUM_LLVM_DIR", &prefix)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}
