//! Compile the compiler-host bindings against the pinned static SDK.
use std::path::Path;

#[path = "../host_cpp.rs"]
mod host_cpp;
#[path = "../host_llvm.rs"]
pub mod host_llvm;

const LLD: &[&str] = &["lldELF", "lldMachO", "lldCOFF", "lldWasm", "lldCommon"];

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=wrappers/target.c");
    println!("cargo:rerun-if-changed=wrappers/subtarget.cpp");
    println!("cargo:rerun-if-changed=src/lld/linker.cpp");
    let (dir, config) = host_llvm::resolve(
        &["llvm-c/Core.h", "llvm-c/lto.h", "llvm/MC/TargetRegistry.h"],
        &["LLVMCore", "LTOStatic"],
    );
    let include = dir.join("include");
    let libs = dir.join("lib");
    println!("cargo:rustc-link-search=native={}", libs.display());

    cc::Build::new()
        .file("wrappers/target.c")
        .include(&include)
        .compile("verum_target_wrappers");
    compile_cpp_binding(
        "wrappers/subtarget.cpp",
        &config,
        &include,
        "verum_subtarget_binding",
        &[],
    );
    if cfg!(feature = "lld") {
        for header in ["Driver.h", "Version.h", "Version.inc"] {
            host_llvm::require(&include.join("lld/Common").join(header));
        }
        for name in LLD {
            host_llvm::require(&host_llvm::archive(&libs, name));
        }
        let backends = ["ELF", "MACHO", "COFF", "WASM"];
        let defines = backends.map(|name| format!("LLD_HAS_{name}"));
        compile_cpp_binding(
            "src/lld/linker.cpp",
            &config,
            &include,
            "verum_lld_wrapper",
            &defines,
        );
        println!("cargo:rustc-cfg=verum_lld_embedded");
        for name in backends {
            println!(
                "cargo:rustc-cfg=verum_lld_has_{}",
                name.to_ascii_lowercase()
            );
        }
        // Static link order is wrapper -> drivers -> lldCommon -> LLVM.
        for name in LLD {
            println!("cargo:rustc-link-lib=static={name}");
        }
    }

    // LLVMLTO implements the C++ backend. The compiler host also uses
    // llvm-c/lto.h, which upstream otherwise ships as a shared tool.
    // A distinct archive name excludes the Windows import library.
    println!("cargo:rustc-link-lib=static=LTOStatic");
    // MLIR C bindings own MLIR linkage. The LLVM C API has no MLIR dependency.
    host_llvm::link_llvm(&dir, &config, &[]);
    link_system_libraries();
}

/// LLVM/LLD compiler-host bindings only. No generated Verum operations.
fn compile_cpp_binding(
    source: impl AsRef<Path>,
    config: &Path,
    include_dir: &Path,
    name: &str,
    defines: &[String],
) {
    let mut build = cc::Build::new();
    host_cpp::configure(&mut build, config, include_dir);
    build.file(source).std("c++17");
    for def in defines {
        build.define(def.as_str(), None);
    }
    build.compile(name);
}

/// Link system libraries required by LLVM
fn link_system_libraries() {
    #[cfg(target_os = "linux")]
    {
        println!("cargo:rustc-link-lib=pthread");
        println!("cargo:rustc-link-lib=dl");
        println!("cargo:rustc-link-lib=m");
        println!("cargo:rustc-link-lib=rt");
    }

    #[cfg(target_os = "macos")]
    {
        println!("cargo:rustc-link-lib=pthread");
        println!("cargo:rustc-link-lib=framework=CoreFoundation");
        println!("cargo:rustc-link-lib=framework=Security");
    }

    #[cfg(target_os = "windows")]
    {
        println!("cargo:rustc-link-lib=ole32");
        println!("cargo:rustc-link-lib=uuid");
        println!("cargo:rustc-link-lib=shell32");
        println!("cargo:rustc-link-lib=advapi32");
    }
}
