//! Bind all installed MLIR C headers, following mlir-sys 230.0.2.
use std::{
    env, fs,
    path::{Path, PathBuf},
};

#[path = "../host_llvm.rs"]
pub mod host_llvm;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let (dir, config) = host_llvm::resolve(
        &[
            "mlir-c/IR.h",
            "mlir-c/RegisterEverything.h",
            "mlir-c/Target/LLVMIR.h",
        ],
        &["MLIRCAPIIR", "MLIRIR", "MLIRCAPIRegisterEverything"],
    );
    let include = dir.join("include");
    let libs = dir.join("lib");
    println!("cargo:rustc-link-search=native={}", libs.display());
    host_llvm::link_mlir(&libs);
    host_llvm::link_llvm(&dir, &config, &[]);

    let wrapper = headers(&include).expect("cannot enumerate MLIR C headers");
    bindgen::builder()
        .header_contents("wrapper.h", &wrapper)
        .clang_arg(format!("-I{}", include.display()))
        .parse_callbacks(Box::new(bindgen::CargoCallbacks::new()))
        .generate()
        .expect("Failed to generate MLIR bindings")
        .write_to_file(PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("bindings.rs"))
        .expect("Failed to write bindings");
}

fn headers(include: &Path) -> std::io::Result<String> {
    let mut stack = vec![include.join("mlir-c")];
    let mut names = Vec::new();
    while let Some(dir) = stack.pop() {
        println!("cargo:rerun-if-changed={}", dir.display());
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let path = entry.path();
            if entry.file_type()?.is_dir() {
                if entry.file_name() != "Bindings" {
                    stack.push(path);
                }
            } else if path.extension().is_some_and(|ext| ext == "h") {
                let name = path
                    .strip_prefix(include)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/");
                names.push(format!("#include <{name}>\n"));
            }
        }
    }
    names.sort_unstable();
    Ok(names.concat())
}
