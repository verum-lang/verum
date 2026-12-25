//! Build the optional host-side C API. A disabled solver has no native build.
#[cfg(not(any(feature = "static", feature = "system")))]
fn main() {}

#[cfg(any(feature = "static", feature = "system"))]
fn main() {
    use std::{env, path::PathBuf};
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=CVC5_ROOT");
    println!("cargo:rerun-if-env-changed=CVC5_JOBS");
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap();
    let msvc = env::var("CARGO_CFG_TARGET_ENV").as_deref() == Ok("msvc");
    #[cfg(feature = "static")]
    let root = {
        assert!(
            !msvc,
            "Upstream cvc5 requires MinGW for Windows source builds"
        );
        assert!(
            !cfg!(feature = "system"),
            "Choose exactly one cvc5 linking mode"
        );
        assert!(
            env::var_os("CVC5_ROOT").is_none(),
            "CVC5_ROOT requires system mode"
        );
        let src = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("cvc");
        let version = src.join("cmake/version-base.cmake");
        println!("cargo:rerun-if-changed={}", src.display());
        let contents = std::fs::read_to_string(version)
            .expect("Run git submodule update --init --depth 1 -- crates/cvc5-sys/cvc");
        assert!(
            contents
                .lines()
                .any(|line| line == "set(CVC5_LAST_RELEASE \"1.5.0\")")
                && contents
                    .lines()
                    .any(|line| line == "set(CVC5_IS_RELEASE \"true\")"),
            "cvc5-sys requires the pinned cvc5 1.5.0 sources"
        );
        let mut build = cmake::Config::new(&src);
        build
            .profile("Safe")
            .define("CMAKE_INSTALL_LIBDIR:PATH", "lib")
            .define("CMAKE_POSITION_INDEPENDENT_CODE", "ON")
            .define("BUILD_SHARED_LIBS", "OFF")
            .define("ENABLE_GPL", "OFF")
            .define("ENABLE_AUTO_DOWNLOAD", "ON")
            .define("ENABLE_UNIT_TESTING", "OFF")
            .define("USE_MPFR", "OFF")
            // The upstream Safe profile disables LibPoly. Keep link inputs in sync.
            .define("USE_POLY", "OFF")
            // A system CaDiCaL is not installed into the static prefix. Suppress
            // CMake's host probes and stale cache entries so both dependencies
            // are built from the release's checksummed ExternalProject sources.
            .define("CaDiCaL_INCLUDE_DIR:BOOL", "OFF")
            .define("CaDiCaL_LIBRARIES:BOOL", "OFF")
            .define("GMP_LIBRARIES:BOOL", "OFF")
            .define("BUILD_GMP", "ON");
        if let Ok(jobs) = env::var("CVC5_JOBS") {
            let count = jobs
                .parse::<std::num::NonZeroUsize>()
                .expect("Invalid CVC5_JOBS");
            build.env("CMAKE_BUILD_PARALLEL_LEVEL", count.to_string());
        }
        build.build()
    };
    #[cfg(not(feature = "static"))]
    let root = PathBuf::from(
        env::var_os("CVC5_ROOT").expect("cvc5-system requires CVC5_ROOT pointing at cvc5 1.5.0"),
    );
    let include = root.join("include");
    let header = include.join("cvc5/c/cvc5.h");
    // Do not let clang fill holes in a partial SDK using global include paths.
    for file in [
        "c/cvc5.h",
        "cvc5_export.h",
        "cvc5_kind.h",
        "cvc5_proof_rule.h",
        "cvc5_skolem_id.h",
        "cvc5_types.h",
    ] {
        let path = include.join("cvc5").join(file);
        assert!(path.is_file(), "Missing cvc5 SDK header {}", path.display());
    }
    let version_file = "cmake/cvc5/cvc5ConfigVersion.cmake";
    let mut lib = root.join("lib");
    if !cfg!(feature = "static") && !lib.join(version_file).is_file() {
        let lib64 = root.join("lib64");
        if lib64.join(version_file).is_file() {
            lib = lib64;
        }
    }
    let version = lib.join(version_file);
    let package = std::fs::read_to_string(&version)
        .unwrap_or_else(|error| panic!("Cannot read {}: {error}", version.display()));
    assert!(
        package
            .lines()
            .any(|line| line.trim() == r#"set(PACKAGE_VERSION "1.5.0")"#),
        "Expected cvc5 1.5.0 in {}",
        version.display()
    );
    println!("cargo:rerun-if-changed={}", include.display());
    println!("cargo:rerun-if-changed={}", lib.display());
    println!("cargo:rustc-link-search=native={}", lib.display());
    if cfg!(feature = "static") {
        for name in ["cvc5", "cadical", "gmp"] {
            let archive = lib.join(format!("lib{name}.a"));
            assert!(
                archive.is_file(),
                "Missing static archive {}",
                archive.display()
            );
            println!("cargo:rustc-link-lib=static={name}");
        }
        if os == "windows" {
            // CaDiCaL's CMake link interface is not part of its .a archive.
            println!("cargo:rustc-link-lib=dylib=psapi");
        }
        match os.as_str() {
            "macos" | "freebsd" => println!("cargo:rustc-link-lib=dylib=c++"),
            _ => println!("cargo:rustc-link-lib=dylib=stdc++"),
        }
    } else {
        let file = match os.as_str() {
            "macos" => "libcvc5.dylib",
            "windows" if msvc => "cvc5.lib",
            "windows" => "libcvc5.dll.a",
            _ => "libcvc5.so",
        };
        assert!(
            lib.join(file).is_file(),
            "Missing cvc5 shared library or import library {file}"
        );
        println!("cargo:rustc-link-lib=dylib=cvc5");
    }
    bindgen::Builder::default()
        .header(header.to_str().expect("cvc5 path must be UTF-8"))
        .clang_arg(format!("-I{}", include.display()))
        .allowlist_function("cvc5_.*")
        .prepend_enum_name(false)
        .layout_tests(false)
        .generate_comments(false)
        .generate()
        .expect("Cannot bind the cvc5 C API")
        .write_to_file(PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("cvc5.rs"))
        .expect("Cannot write cvc5 bindings");
}
