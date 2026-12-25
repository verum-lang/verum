//! Build the compiler's native Z3 from the workspace gitlink.
//!
//! Implements the z3-src 504 interface used by z3-sys 0.14. The published
//! 504.1.0 driver bundles Z3 5.4.1 and relies on Cargo configuration discovery
//! to override it. A build started outside this workspace must use 5.5.0 too.

use std::env;
use std::path::{Path, PathBuf};

const VERSION: &str = "5.5.0.0";

pub struct Artifacts {
    include: PathBuf,
    library: PathBuf,
    link_name: &'static str,
}

impl Artifacts {
    pub fn include_dir(&self) -> &Path {
        &self.include
    }

    pub fn lib_dir(&self) -> &Path {
        &self.library
    }

    pub fn print_cargo_metadata(&self) {
        println!(
            "cargo:rustc-link-search=native={}",
            self.lib_dir().display()
        );
        println!("cargo:rustc-link-lib=static={}", self.link_name);
        // A static archive cannot carry CMake's transitive link interface.
        // Read only this installation's metadata. Never query a system Z3.
        let package = std::fs::read_to_string(self.library.join("pkgconfig/z3.pc"))
            .expect("Missing pkg-config metadata from pinned Z3");
        let private = package
            .lines()
            .find_map(|line| line.strip_prefix("Libs.private:"))
            .expect("Missing Z3 private link dependencies");
        // z3-sys handles the C++ runtime. These libraries depend on CMake's
        // atomic probe and the MinGW toolchain respectively.
        for flag in private.split_whitespace() {
            match flag {
                "-latomic" => println!("cargo:rustc-link-lib=atomic"),
                "-ldbghelp" => println!("cargo:rustc-link-lib=dbghelp"),
                _ => {}
            }
        }
        // This runs inside z3-sys (links = "z3"), the direct dependency of verum_smt.
        println!("cargo:verum_native_version={VERSION}");
    }
}

/// Invoked by z3-sys's build script in its own OUT_DIR.
pub fn build() -> Artifacts {
    println!("cargo:rerun-if-env-changed=Z3_SYS_Z3_HEADER");
    assert!(
        env::var_os("Z3_SYS_Z3_HEADER").is_none(),
        "Unset Z3_SYS_Z3_HEADER to use the headers installed by the pinned Z3 build"
    );
    // env! captures this driver's location. At run time CARGO_MANIFEST_DIR
    // belongs to z3-sys, which may be in a registry cache on a different disk.
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .expect("z3-src must be in the workspace crates directory")
        .join("vendor/z3");
    for item in ["CMakeLists.txt", "cmake", "scripts", "src"] {
        println!("cargo:rerun-if-changed={}", source.join(item).display());
    }
    let version = std::fs::read_to_string(source.join("scripts/VERSION.txt"))
        .expect("Missing Z3 version. Run git submodule update --init --depth 1 -- vendor/z3");
    assert_eq!(
        version.trim(),
        VERSION,
        "Wrong native Z3 source. Run git submodule update --init --depth 1 -- vendor/z3"
    );

    let msvc = env::var("CARGO_CFG_TARGET_ENV").as_deref() == Ok("msvc");
    let mut project = cmake::Config::new(&source);
    project
        .define("Z3_BUILD_LIBZ3_CORE", "ON")
        .define("CMAKE_INSTALL_INCLUDEDIR:PATH", "include")
        .define("CMAKE_INSTALL_LIBDIR:PATH", "lib")
        .define("CMAKE_INSTALL_PKGCONFIGDIR:PATH", "lib/pkgconfig");
    for flag in [
        "BUILD_SHARED_LIBS",
        // Z3 gives the historical spelling precedence even in a reused CMake cache.
        "Z3_BUILD_LIBZ3_SHARED",
        "Z3_BUILD_EXECUTABLE",
        "Z3_BUILD_TEST_EXECUTABLES",
        "Z3_ENABLE_EXAMPLE_TARGETS",
        "Z3_USE_LIB_GMP",
        "Z3_INCLUDE_GIT_HASH",
        "Z3_INCLUDE_GIT_DESCRIBE",
    ] {
        project.define(flag, "OFF");
    }
    for name in ["CMAKE_CXX_COMPILER_LAUNCHER", "CMAKE_C_COMPILER_LAUNCHER"] {
        println!("cargo:rerun-if-env-changed={name}");
        if let Some(program) = env::var_os(name) {
            project.define(name, program);
        }
    }
    if msvc {
        let features = env::var("CARGO_CFG_TARGET_FEATURE").unwrap_or_default();
        let static_crt = features.split(',').any(|feature| feature == "crt-static");
        let runtime = if static_crt {
            "MultiThreaded"
        } else {
            "MultiThreadedDLL"
        };
        project
            .static_crt(static_crt)
            .define("CMAKE_MSVC_RUNTIME_LIBRARY", runtime);
    } else if env::var("CARGO_CFG_TARGET_FAMILY").as_deref() == Ok("wasm") {
        project.no_default_flags(true).cxxflag("-fexceptions");
    }
    let install = project.build();
    let include = install.join("include");
    for file in ["z3.h", "z3_version.h"] {
        assert!(
            include.join(file).is_file(),
            "Missing Z3 header {file} in {}",
            include.display()
        );
    }
    let header = std::fs::read_to_string(include.join("z3_version.h"))
        .expect("Cannot read installed Z3 version header");
    let full = format!(r#"#define Z3_FULL_VERSION "{VERSION}""#);
    assert!(
        header
            .lines()
            .any(|line| line.split_whitespace().eq(full.split_whitespace())),
        "Z3 header in {} does not match native {VERSION}",
        include.display()
    );
    let (link_name, archive) = if msvc {
        ("libz3-static", "libz3-static.lib")
    } else {
        ("z3", "libz3.a")
    };
    let library = install.join("lib");
    assert!(
        library.join(archive).is_file(),
        "Missing static Z3 archive {archive} in {}",
        library.display()
    );
    Artifacts {
        include,
        library,
        link_name,
    }
}
