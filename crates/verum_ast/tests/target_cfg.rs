use verum_ast::cfg::TargetConfig;

#[test]
fn desktop_runtime_follows_target_and_explicit_profiles_replace_it() {
    for triple in [
        "aarch64-apple-darwin",
        "x86_64-apple-darwin",
        "x86_64-unknown-linux-gnu",
        "aarch64-unknown-linux-musl",
        "x86_64-pc-windows-msvc",
    ] {
        let target = TargetConfig::for_target(triple);
        assert!(target.is_set("runtime"), "{triple}");
        assert!(target.matches("runtime", "full"), "{triple}");
        for profile in ["single_thread", "no_async", "no_heap", "embedded"] {
            let mut selected = target.clone();
            selected.set_custom("runtime", profile);
            assert!(selected.matches("runtime", profile));
            assert!(!selected.matches("runtime", "full"), "{triple} {profile}");
        }
    }
    for triple in [
        "wasm32-unknown-unknown",
        "wasm32-wasi",
        "aarch64-unknown-none",
        "riscv64-unknown-freebsd",
        "i686-pc-windows-msvc",
        "wasm32-unknown-linux",
    ] {
        let target = TargetConfig::for_target(triple);
        assert!(!target.is_set("runtime"), "{triple}");
        assert!(!target.matches("runtime", "full"), "{triple}");
    }
}

#[test]
fn archive_and_explicit_host_target_select_the_same_runtime() {
    let host = TargetConfig::host();
    let explicit =
        TargetConfig::for_target(&format!("{}-unknown-{}", host.target_arch, host.target_os));
    assert_eq!(host.is_set("runtime"), explicit.is_set("runtime"));
    assert_eq!(
        host.matches("runtime", "full"),
        explicit.matches("runtime", "full")
    );
}

#[test]
fn an_unknown_vendor_does_not_replace_the_os() {
    for (triple, os) in [
        ("aarch64-unknown-linux", "linux"),
        ("riscv64-unknown-freebsd", "freebsd"),
        ("wasm32-unknown-unknown", "unknown"),
    ] {
        let target = TargetConfig::for_target(triple);
        assert_eq!(target.target_vendor.as_str(), "unknown");
        assert!(target.matches("target_os", os), "{triple}: {target:?}");
        assert_eq!(target.target_env.as_str(), "");
        if os != "unknown" {
            assert!(target.is_set("unix"));
        }
    }
}

#[test]
fn bare_metal_abbreviations_keep_the_abi_environment() {
    let target = TargetConfig::for_target("thumbv7em-none-eabihf");
    assert!(target.matches("target_os", "none"));
    assert!(target.matches("target_env", "eabihf"));
    assert!(target.matches("target_vendor", "unknown"));
}

#[test]
fn explicit_source_targets_require_known_layout_and_system() {
    for triple in [
        "x86_64-unknown-linux-gnu",
        "i686-pc-windows-msvc",
        "aarch64-apple-darwin",
        "riscv64-unknown-freebsd",
        "wasm32-unknown-unknown",
        "wasm32-wasi",
        "aarch64-unknown-none",
    ] {
        assert_eq!(
            TargetConfig::check_source_target(triple),
            Ok(()),
            "{triple}"
        );
    }
    for triple in [
        "",
        "linux",
        "x86_64-unknown-linux-gnu-extra",
        "aarch64--darwin",
        "aarch64-unknown-linux ",
        "mystery-unknown-linux",
        "x86_64-unknown-linuz",
        "x86_64-linux-gnu",
    ] {
        assert!(
            TargetConfig::check_source_target(triple).is_err(),
            "{triple}"
        );
    }
    assert!(TargetConfig::for_target("i686-pc-windows-msvc").matches("target_pointer_width", "32"));
}

#[test]
fn embedded_constructors_and_explicit_triples_share_the_data_layout() {
    for (triple, named, width, abi) in [
        (
            "thumbv6m-none-eabi",
            TargetConfig::thumbv6m_none_eabi(),
            "32",
            "eabi",
        ),
        (
            "thumbv7m-none-eabi",
            TargetConfig::thumbv7m_none_eabi(),
            "32",
            "eabi",
        ),
        (
            "thumbv7em-none-eabihf",
            TargetConfig::thumbv7em_none_eabihf(),
            "32",
            "eabihf",
        ),
        (
            "thumbv8m.main-none-eabihf",
            TargetConfig::thumbv8m_main_none_eabihf(),
            "32",
            "eabihf",
        ),
        ("avr-unknown-none", TargetConfig::avr_unknown(), "16", ""),
        (
            "msp430-none-elf",
            TargetConfig::msp430_none_elf(),
            "16",
            "elf",
        ),
        (
            "riscv32imc-unknown-none-elf",
            TargetConfig::riscv32imc_unknown_none_elf(),
            "32",
            "elf",
        ),
        (
            "riscv64gc-unknown-none-elf",
            TargetConfig::riscv64gc_unknown_none_elf(),
            "64",
            "elf",
        ),
        (
            "xtensa-espressif-none-elf",
            TargetConfig::xtensa_esp32_none_elf(),
            "32",
            "elf",
        ),
    ] {
        let cfg = TargetConfig::for_target(triple);
        assert_eq!(cfg.target_arch.as_str(), triple.split('-').next().unwrap());
        for target in [&cfg, &named] {
            assert!(
                target.matches("target_arch", cfg.target_arch.as_str()),
                "{triple}"
            );
            assert!(target.matches("target_os", "none"), "{triple}");
            assert!(target.matches("target_env", abi), "{triple}");
            assert!(target.matches("target_pointer_width", width), "{triple}");
            assert!(target.matches("target_endian", "little"), "{triple}");
            assert!(!target.is_set("runtime"), "{triple}");
            assert!(!target.is_set("unix"), "{triple}");
        }
    }
}

#[test]
fn target_metadata_does_not_grant_a_source_profile_or_desktop_runtime() {
    for triple in [
        "thumbv8m.main-none-eabihf",
        "thumbv7em-none-eabi",
        "avr-unknown-none",
        "msp430-none-elf",
        "rv32-none-elf",
        "riscv32imac-unknown-none-elf",
        "bpfeb-unknown-none",
        "x86_64-unknown-linux-gnux32",
        "aarch64-unknown-linux-gnu_ilp32",
    ] {
        let cfg = TargetConfig::for_target(triple);
        assert_ne!(cfg.target_pointer_width.as_str(), "unknown", "{triple}");
        assert!(
            TargetConfig::check_source_target(triple).is_err(),
            "{triple}"
        );
        assert!(!cfg.is_set("runtime"), "{triple}");
    }
    for triple in [
        "x86_64-unknown-linux-msvc",
        "aarch64-pc-windows-msvc",
        "x86_64-unknown-linux-experimental",
    ] {
        assert!(
            !TargetConfig::for_target(triple).is_set("runtime"),
            "{triple}"
        );
    }
    assert!(TargetConfig::bare_metal("bpfeb", 64).matches("target_endian", "big"));
    for triple in [
        "thumbv8m..main-none-eabi",
        "thumbv8m.extra-none-eabihf",
        "thumbv7emulator-none-eabi",
        "amdgpu9..00-amd-amdhsa",
        "amdgpu13.10extra-amd-amdhsa",
        "amdgpu999-amd-amdhsa",
        "riscv32typo-unknown-none-elf",
        "aarch64--linux",
        "x86_64-unknown-linux-gnu-extra",
        "unknown64-vendor64-linux",
        "",
    ] {
        let cfg = TargetConfig::for_target(triple);
        assert!(
            TargetConfig::check_source_target(triple).is_err(),
            "{triple}"
        );
        assert!(cfg.matches("target_pointer_width", "unknown"), "{triple}");
        assert!(cfg.matches("target_endian", "unknown"), "{triple}");
        assert!(!cfg.is_set("runtime"), "{triple}");
    }
}

#[test]
fn wasm_family_does_not_imply_a_wasi_runtime() {
    let bare = TargetConfig::wasm32_unknown();
    assert!(bare.is_set("wasm"));
    assert!(bare.matches("target_os", "unknown"));
    assert!(!bare.matches("target_os", "wasi"));
    for triple in ["wasm32-wasi", "wasm32-wasip1-threads", "wasm32-wasip2"] {
        let wasi = TargetConfig::for_target(triple);
        assert!(wasi.is_set("wasm"));
        assert!(wasi.matches("target_os", "wasi"));
        assert!(!wasi.is_set("runtime"));
    }
}

#[test]
fn android_api_levels_and_llvm_expansion_select_the_same_mobile_profile() {
    for (input, normalized, abi) in [
        (
            "aarch64-linux-android24",
            "aarch64-unknown-linux-android24",
            "",
        ),
        (
            "armv7a-linux-androideabi21",
            "armv7a-unknown-linux-android21",
            "eabi",
        ),
    ] {
        let cfg = TargetConfig::for_target(input);
        assert_eq!(cfg, TargetConfig::for_target(normalized));
        assert!(cfg.matches("target_os", "android"));
        assert!(cfg.matches("target_vendor", "unknown"));
        assert!(cfg.matches("target_env", abi));
        assert!(cfg.is_set("android") && cfg.is_set("unix"));
        assert!(!cfg.is_set("linux") && !cfg.is_set("runtime"));
        assert_eq!(cfg, TargetConfig::for_target(&cfg.to_string()));
        assert!(TargetConfig::check_source_target(input).is_err());
        assert!(TargetConfig::check_source_target(normalized).is_err());
    }
    assert_eq!(
        TargetConfig::android_aarch64(),
        TargetConfig::for_target("aarch64-linux-android24")
    );
}

#[test]
fn malformed_versions_do_not_select_mobile_or_desktop_platforms() {
    for triple in [
        "aarch64-linux-android24x",
        "aarch64-unknown-linux-android0",
        "aarch64-unknown-linux-android4294967296",
        "armv7a-linux-androideabi2x",
        "arm64_32-apple-watchos8..0",
        "aarch64-apple-macosx.13",
    ] {
        let cfg = TargetConfig::for_target(triple);
        assert!(cfg.matches("target_os", "unknown"), "{triple}");
        assert!(!cfg.is_set("runtime"));
        assert!(TargetConfig::check_source_target(triple).is_err());
    }
}

#[test]
fn data_layout_is_not_a_runtime_or_source_admission_ticket() {
    for (triple, width, endian) in [
        ("aarch64_be-unknown-linux-gnu_ilp32", "32", "big"),
        ("aarch64-unknown-linux-ilp32", "64", "little"),
        ("mips64-unknown-linux-gnuabin32", "32", "big"),
        ("mips64el-unknown-linux-gnuabin32", "32", "little"),
        ("arm64_32-apple-watchos8.0", "32", "little"),
        ("aarch64_32-apple-watchos8.0", "32", "little"),
        ("lanai-unknown-unknown", "32", "big"),
        ("loongarch32-unknown-elf", "32", "little"),
        ("ve-unknown-linux-gnu", "64", "little"),
        ("amdgpu-amd-amdhsa", "64", "little"),
        ("amdgpu9.00-amd-amdhsa", "64", "little"),
        ("amdgpu13.10-amd-amdhsa", "64", "little"),
        ("spirv64-unknown-unknown", "64", "little"),
        ("nvptx64-nvidia-cuda", "64", "little"),
        ("xcore-unknown-unknown", "32", "little"),
    ] {
        let cfg = TargetConfig::for_target(triple);
        assert!(cfg.matches("target_pointer_width", width), "{triple}");
        assert!(cfg.matches("target_endian", endian), "{triple}");
        assert!(!cfg.is_set("runtime"), "{triple}");
        assert!(
            TargetConfig::check_source_target(triple).is_err(),
            "{triple}"
        );
        assert_eq!(cfg, TargetConfig::for_target(&cfg.to_string()), "{triple}");
    }
    assert!(TargetConfig::check_source_target("aarch64-apple-watchos").is_err());
}

#[test]
fn linux_ilp32_data_pointers_survive_vendor_expansion() {
    for (arch, abi, endian) in [
        ("x86_64", "gnux32", "little"),
        ("amd64", "gnux32", "little"),
        ("x86_64", "muslx32", "little"),
        ("aarch64", "gnu_ilp32", "little"),
        ("aarch64_be", "gnu_ilp32", "big"),
        ("mips64", "gnuabin32", "big"),
        ("mips64el", "gnuabin32", "little"),
    ] {
        let short = format!("{arch}-linux-{abi}");
        let long = format!("{arch}-unknown-linux-{abi}");
        let cfg = TargetConfig::for_target(&short);
        assert_eq!(cfg, TargetConfig::for_target(&long), "{short}");
        assert_eq!(TargetConfig::os_for_target(&short), "linux");
        assert!(cfg.matches("target_env", abi));
        assert!(cfg.matches("target_pointer_width", "32"));
        assert!(cfg.matches("target_endian", endian));
        assert!(!cfg.is_set("runtime"));
    }
}
