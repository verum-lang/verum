#[path = "../src/lld/release.rs"]
mod release;

#[test]
fn reads_the_linker_release_with_optional_vendor_and_revision() {
    for banner in [
        "LLD 23.1.8",
        "Homebrew LLD 23.1.8 (revision)",
        "LLD 23.1.8 (compatible with GNU linkers)\n",
    ] {
        assert_eq!(release::parse(banner), Some("23.1.8"));
    }
}

#[test]
fn does_not_mistake_llvm_or_a_revision_for_the_linker_version() {
    for banner in [
        "",
        "LLD",
        "LLVM 23.1.8",
        "LLD 23.1.8git",
        "LLD 23.1.7 (LLVM 23.1.8)",
        "Vendor 23.1.8 LLD 23.1.9",
        "error\nLLD 23.1.8",
    ] {
        assert_ne!(release::parse(banner), Some("23.1.8"));
    }
}
