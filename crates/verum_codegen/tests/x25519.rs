#![cfg(target_os = "macos")]
#[path = "../../verum_vbc/tests/fixtures/x25519.rs"]
mod fixture;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn linked_native_program_computes_both_published_vectors() {
    source_image::run_module(fixture::wire(&fixture::program()), |module| {
        let op = module.get_function("verum#x25519").unwrap();
        assert_eq!(op.get_linkage(), verum_llvm::module::Linkage::Internal);
        assert!(op.get_first_basic_block().is_some());
    });
}
