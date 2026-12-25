//! Resolve the driver before any input is opened, independently of host and LTO.
use verum_codegen::link::{LinkError, LinkSession, LinkerFlavor, OutputFormat, Platform};

fn session() -> LinkSession {
    LinkSession::new().output("image").add_object("unread.o")
}

#[test]
fn direct_and_lto_share_cross_target_drivers() {
    use LinkerFlavor::{Coff, Elf, MachO, Wasm};
    for (triple, driver) in [
        ("x86_64-unknown-linux-gnu", Elf),
        ("aarch64-linux-gnu", Elf),
        ("armv7-none-eabi", Elf),
        ("thumbv7em-none-eabihf", Elf),
        ("riscv32-none-elf", Elf),
        ("riscv64-unknown-elf", Elf),
        ("powerpc64le-unknown-linux-gnu", Elf),
        ("s390x-ibm-linux-gnu", Elf),
        ("bpfel", Elf),
        ("bpfeb-unknown-none", Elf),
        ("x86_64-unknown-freebsd14.0", Elf),
        ("aarch64-unknown-openbsd", Elf),
        ("x86_64-unknown-netbsd", Elf),
        ("arm64-apple-macosx13.0", MachO),
        ("x86_64-apple-darwin", MachO),
        ("arm64-apple-ios17.0-simulator", MachO),
        ("aarch64-pc-windows-msvc", Coff),
        ("x86_64-w64-mingw32", Coff),
        ("i686-pc-win32", Coff),
        ("wasm32-unknown-unknown", Wasm),
        ("wasm32-wasi", Wasm),
        ("wasm32-wasip1-threads", Wasm),
        ("wasm64-unknown-unknown", Wasm),
    ] {
        for link in [
            session(),
            session().enable_thin_lto(),
            session().enable_full_lto(),
        ] {
            let ready = link.target(triple).build().unwrap();
            assert_eq!(ready.linker_flavor(), driver, "{triple}");
        }
    }
    assert_eq!(
        session().build().unwrap().linker_flavor(),
        LinkerFlavor::native()
    );
    assert_eq!(
        session()
            .output_format(OutputFormat::Wasm)
            .build()
            .unwrap()
            .linker_flavor(),
        Wasm
    );
    assert_eq!(
        Platform::from_triple("wasm32-wasip2"),
        Some(Platform::WasmWasi)
    );
    assert_eq!(
        Platform::from_triple("riscv64-unknown-elf"),
        Some(Platform::Embedded)
    );
}

#[test]
fn unknown_or_conflicting_targets_are_rejected_before_link_or_lto() {
    for bad in [
        "",
        "notarget-unknown-linux-gnu",
        "x86_64-unknown-mystery",
        "x86_64-unknown-notlinux",
        "x86_64-unknown-none-msvc",
        "x86_64-unknown-linux-gnu-coff",
        "wasm32-unknown-linux",
        "arm-none-eabi\0windows",
    ] {
        for link in [session(), session().enable_full_lto()] {
            let err = link.target(bad).build().err().expect("unusable target");
            assert!(
                matches!(err, LinkError::InvalidConfig(message) if message.contains(&format!("{bad:?}")))
            );
        }
    }
    let mismatch = session()
        .target("arm-none-eabi")
        .with_no_libc(Platform::Windows);
    assert!(matches!(mismatch.build(), Err(LinkError::InvalidConfig(_))));
    let mismatch = session()
        .with_no_libc(Platform::Linux)
        .target("arm-none-eabi");
    assert!(matches!(mismatch.build(), Err(LinkError::InvalidConfig(_))));
    let mismatch = session()
        .target("aarch64-apple-darwin")
        .output_format(OutputFormat::Wasm);
    assert!(matches!(mismatch.build(), Err(LinkError::InvalidConfig(_))));
}
