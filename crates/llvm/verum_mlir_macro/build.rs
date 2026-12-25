//! Resolve TableGen dialect definitions from the same SDK as the C bindings.
#[path = "../host_llvm.rs"]
pub mod host_llvm;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let (dir, _) = host_llvm::resolve(&["mlir/IR/OpBase.td"], &["LLVMTableGen"]);
    // The proc macro invokes TableGen directly. rustc cannot discover files
    // reached through its include directives from OpBase.td alone.
    println!(
        "cargo:rerun-if-changed={}",
        dir.join("include/mlir").display()
    );
    println!(
        "cargo:rustc-env=LLVM_INCLUDE_DIRECTORY={}",
        dir.join("include").display()
    );
}
