//! Compile the C++ host interfaces using the SDK's ABI choices.
use std::path::Path;

pub fn configure(build: &mut cc::Build, config: &Path, include: &Path) {
    println!("cargo:rerun-if-changed=../host_cpp.rs");
    build.cpp(true);
    let msvc = build.get_compiler().is_like_msvc();
    if msvc {
        build.include(include);
    } else {
        build.flag("-isystem").flag(include);
    }

    // The prefix may contain spaces. Pass paths to cc directly and import
    // only the ABI options from llvm-config, never the -I or -std switches.
    for flag in crate::host_llvm::config(config, &["--cxxflags"]).split_whitespace() {
        if flag.starts_with("-D")
            || flag.starts_with("/D")
            || flag.starts_with("-stdlib=")
            || matches!(flag, "-fno-exceptions" | "-funwind-tables" | "/EHs-c-")
        {
            build.flag(flag);
        }
    }
    match crate::host_llvm::config(config, &["--has-rtti"]).as_str() {
        "YES" => {}
        "NO" => {
            build.flag(if msvc { "/GR-" } else { "-fno-rtti" });
        }
        other => panic!("unexpected llvm-config --has-rtti: {other:?}"),
    }
    match crate::host_llvm::config(config, &["--assertion-mode"]).as_str() {
        "ON" => {}
        "OFF" => {
            build.define("NDEBUG", None);
        }
        other => panic!("unexpected llvm-config --assertion-mode: {other:?}"),
    }
}
