//! A cross target must mean the same thing in the source, compiler and archive.
use verum_ast::cfg::TargetConfig;
use verum_compiler::target_spec::TargetSpec;
use verum_vbc::cfg_key::{CfgKey, Endian, PtrWidth, TargetOs};
use verum_vbc::types::StringId;

#[test]
fn explicit_target_axes_are_consistent() {
    use Endian::{Big, Little};
    use PtrWidth::{Bits32, Bits64, Custom};
    for (triple, arch, os, width, endian) in [
        ("thumbv6m-none-eabi", "thumbv6m", "none", Bits32, Little),
        ("thumbv7em-none-eabihf", "thumbv7em", "none", Bits32, Little),
        (
            "thumbv8m.main-none-eabihf",
            "thumbv8m.main",
            "none",
            Bits32,
            Little,
        ),
        ("armv7-none-eabi", "armv7", "none", Bits32, Little),
        ("avr-unknown-none", "avr", "none", Custom(16), Little),
        ("msp430-none-elf", "msp430", "none", Custom(16), Little),
        ("rv32-none-elf", "riscv32", "none", Bits32, Little),
        (
            "riscv32imac-unknown-none-elf",
            "riscv32imac",
            "none",
            Bits32,
            Little,
        ),
        ("riscv64-unknown-elf", "riscv64", "none", Bits64, Little),
        ("bpfeb-unknown-none", "bpfeb", "none", Bits64, Big),
        ("bpfel-unknown-none", "bpfel", "none", Bits64, Little),
        (
            "wasm32-unknown-unknown",
            "wasm32",
            "unknown",
            Bits32,
            Little,
        ),
        ("wasm32-wasi", "wasm32", "wasi", Bits32, Little),
        ("mips-unknown-linux-gnu", "mips", "linux", Bits32, Big),
        (
            "powerpc64-apple-linux-gnu",
            "powerpc64",
            "linux",
            Bits64,
            Big,
        ),
        ("aarch64-linux-gnu", "aarch64", "linux", Bits64, Little),
        ("arm64-apple-macosx13.0", "arm64", "macos", Bits64, Little),
        ("i686-pc-win32", "x86", "windows", Bits32, Little),
        ("aarch64-apple-darwin", "aarch64", "macos", Bits64, Little),
        (
            "x86_64-unknown-linux-gnux32",
            "x86_64",
            "linux",
            Bits32,
            Little,
        ),
    ] {
        let source = TargetConfig::for_target(triple);
        let spec = TargetSpec::from_triple(Some(triple));
        assert_eq!(spec.triple.as_str(), triple);
        let width_text = match width {
            Bits32 => "32",
            Bits64 => "64",
            Custom(16) => "16",
            _ => unreachable!(),
        };
        let endian_text = match endian {
            Big => "big",
            Little => "little",
        };
        for (axis, value) in [
            ("target_arch", arch),
            ("target_os", os),
            ("target_pointer_width", width_text),
            ("target_endian", endian_text),
        ] {
            assert!(source.matches(axis, value), "{triple} {axis}");
            assert_eq!(
                spec.matches_predicate(axis, value),
                Some(true),
                "{triple} {axis}"
            );
        }
        let key = CfgKey::for_triple(triple, &mut |_| StringId(0));
        let archive_os = match os {
            "none" | "unknown" => TargetOs::None,
            "wasi" => TargetOs::Wasi,
            "linux" => TargetOs::Linux,
            "macos" => TargetOs::Darwin,
            "windows" => TargetOs::Windows,
            _ => unreachable!(),
        };
        assert_eq!(key.os, Some(archive_os), "{triple}");
        assert_eq!(key.ptr_width, Some(width), "{triple}");
        assert_eq!(key.endian, Some(endian), "{triple}");
    }
}

#[test]
fn explicit_unknowns_do_not_choose_host_or_an_accidental_archive_variant() {
    for triple in [
        "",
        "-apple-darwin",
        "x86_64--linux",
        "x86_64-unknown-linux-gnu-extra",
        "typo64-linux-notlinux",
        "unknown-pc-notwindows",
    ] {
        let spec = TargetSpec::from_triple(Some(triple));
        assert_eq!(spec.triple.as_str(), triple);
        assert_eq!(spec.pointer_width.as_str(), "unknown", "{triple}");
        assert_eq!(spec.endian.as_str(), "unknown", "{triple}");
        assert!(
            !matches!(spec.os.as_str(), "linux" | "windows" | "macos"),
            "{triple}"
        );
        let key = CfgKey::for_triple(triple, &mut |_| StringId(0));
        assert!(
            !matches!(
                key.os,
                Some(TargetOs::Linux | TargetOs::Windows | TargetOs::Darwin)
            ),
            "{triple}"
        );
        assert_eq!(key.ptr_width, None);
        assert_eq!(key.endian, None);
        for width in [PtrWidth::Bits32, PtrWidth::Bits64, PtrWidth::Custom(16)] {
            assert!(
                !CfgKey {
                    ptr_width: Some(width),
                    ..CfgKey::default()
                }
                .matches(&key)
            );
        }
    }
}

#[test]
fn platform_names_survive_archive_interning_and_versions_stay_in_raw_triples() {
    for (triple, os) in [
        ("aarch64-linux-android24", "android"),
        ("armv7a-linux-androideabi21", "android"),
        ("arm64_32-apple-watchos8.0", "watchos"),
        ("arm64-apple-ios16.0", "ios"),
        ("nvptx64-nvidia-cuda", "cuda"),
        ("amdgpu9.00-amd-amdhsa", "amdhsa"),
        ("amdgpu13.10-amd-amdhsa", "amdhsa"),
    ] {
        let spec = TargetSpec::parse_triple(triple);
        assert_eq!(spec.triple.as_str(), triple);
        assert_eq!(spec.os.as_str(), os);
        let key = CfgKey::for_triple(triple, &mut |token| {
            if token == os {
                StringId(1)
            } else {
                StringId(2)
            }
        });
        assert_eq!(key.os, Some(TargetOs::Other(StringId(1))), "{triple}");
    }
    for triple in [
        "lanai-unknown-unknown",
        "xcore-unknown-unknown",
        "spirv64-unknown-unknown",
    ] {
        let key = CfgKey::for_triple(triple, &mut |_| StringId(1));
        assert_eq!(key.os, Some(TargetOs::None), "{triple}");
        assert!(key.arch.is_some());
    }
}
