//! Build the compiler-host TableGen bindings from the pinned static SDK.
use std::{
    env,
    ffi::OsStr,
    path::{Path, PathBuf},
};

#[path = "../host_cpp.rs"]
mod host_cpp;
#[path = "../host_llvm.rs"]
pub mod host_llvm;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=wrapper.h");
    println!("cargo:rerun-if-changed=cc");
    let (dir, config) = host_llvm::resolve(&["llvm/TableGen/Record.h"], &["LLVMTableGen"]);
    let include = dir.join("include");
    println!(
        "cargo:rustc-link-search=native={}",
        dir.join("lib").display()
    );
    build_c_library(&config, &include);
    host_llvm::link_llvm(&dir, &config, &["tablegen"]);
    generate_bindings(&include);
}

fn build_c_library(config: &Path, include: &Path) {
    let mut sources = Vec::new();
    for entry in std::fs::read_dir("cc/lib").expect("cannot read TableGen host sources") {
        let file = entry.unwrap().path();
        if file.extension() == Some(OsStr::new("cpp")) {
            sources.push(file);
        }
    }
    sources.sort_unstable();
    let mut build = cc::Build::new();
    host_cpp::configure(&mut build, config, include);
    build.files(sources).include("cc/include").std("c++20");
    if !build.get_compiler().is_like_msvc() {
        build.flag("-Werror");
    }
    build.compile("CTableGen");
}

/// Generate Rust bindings for TableGen
fn generate_bindings(include_dir: &Path) {
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());

    bindgen::builder()
        .header(manifest_dir.join("wrapper.h").to_string_lossy())
        .clang_arg(format!("-I{}", manifest_dir.join("cc/include").display()))
        .clang_arg(format!("-I{}", include_dir.display()))
        .default_enum_style(bindgen::EnumVariation::ModuleConsts)
        .parse_callbacks(Box::new(bindgen::CargoCallbacks::new()))
        .generate()
        .expect("Failed to generate TableGen bindings")
        .write_to_file(out_dir.join("bindings.rs"))
        .expect("Failed to write bindings");
}
