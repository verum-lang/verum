//! Compare source cfg to the actual backend used for each SDK emission probe.
//! This test has its own process because initializing LLVM registers global state.
use serde::Deserialize;
use verum_ast::cfg::TargetConfig;
use verum_codegen::llvm::target_settings::TargetSettings;
use verum_common::{List, Text};
use verum_llvm::{
    OptimizationLevel,
    targets::{ByteOrdering, RelocMode},
};
use verum_vbc::cfg_key::{CfgKey, Endian, PtrWidth};
use verum_vbc::types::StringId;

#[derive(Deserialize)]
struct Profile {
    triple: Text,
    #[serde(default)]
    cpu: Text,
    #[serde(default)]
    features: Text,
}

#[test]
fn source_and_archive_match_each_sdk_target_machine() {
    let profiles: List<Profile> =
        serde_json::from_str(include_str!("../../../llvm/emission-profiles.json")).unwrap();
    assert!(!profiles.is_empty());
    for profile in profiles {
        let name = profile.triple.as_str();
        let settings = TargetSettings::resolve(
            Some(name),
            Some(profile.cpu.as_str()),
            Some(profile.features.as_str()),
        )
        .unwrap();
        let machine = settings
            .machine_with_options(OptimizationLevel::Aggressive, RelocMode::Default)
            .unwrap_or_else(|error| panic!("cannot create target machine for {name}: {error}"));
        for (cpu, features) in [
            ("invalid-verum-processor", ""),
            ("", "+invalid-verum-feature"),
        ] {
            let invalid = TargetSettings::resolve(Some(name), Some(cpu), Some(features)).unwrap();
            assert!(
                invalid.machine().is_err(),
                "{name} accepted {cpu}/{features}"
            );
        }
        let layout = machine.get_target_data();
        // Address space zero is the default data pointer ABI. In particular
        // AVR program pointers and AMDGPU private pointers may be different.
        let bits = layout.get_pointer_byte_size(None) * 8;
        let (order, endian) = match layout.get_byte_ordering() {
            ByteOrdering::LittleEndian => ("little", Endian::Little),
            ByteOrdering::BigEndian => ("big", Endian::Big),
        };
        let width = match bits {
            32 => PtrWidth::Bits32,
            64 => PtrWidth::Bits64,
            other => PtrWidth::Custom(other.try_into().unwrap()),
        };
        let source = TargetConfig::for_target(name);
        assert_eq!(
            source.target_pointer_width.as_str(),
            bits.to_string(),
            "{name}"
        );
        assert_eq!(source.target_endian.as_str(), order, "{name}");
        // We do not compare string-pool IDs across archives.
        let key = CfgKey::for_triple(name, &mut |_| StringId(0));
        assert_eq!(key.ptr_width, Some(width), "{name}");
        assert_eq!(key.endian, Some(endian), "{name}");
    }
    // Known processors can still be incompatible with a specific triple.
    for (name, cpu) in [
        ("amdgpu9.00-amd-amdhsa", "gfx1310"),
        ("amdgpu13.10-amd-amdhsa", "gfx900"),
    ] {
        let invalid = TargetSettings::resolve(Some(name), Some(cpu), None).unwrap();
        assert!(invalid.machine().is_err(), "{name} accepted {cpu}");
    }
}

#[test]
fn target_queries_use_the_os_slot_and_honor_mobile_pointer_width() {
    use verum_codegen::llvm::target_triple::*;
    use verum_llvm::{context::Context, targets::TargetTriple};
    let context = Context::create();
    let module = context.create_module("targets");
    for (triple, os) in [
        ("powerpc64-apple-linux-gnu", "linux"),
        ("x86_64-unknown-linux-msvc", "linux"),
        ("x86_64-arm64-windows-msvc", "windows"),
        ("x86_64-w64-mingw32", "windows"),
        ("x86_64-windows-msvc", "windows"),
        ("arm64-apple-ios17.0-simulator", "darwin"),
        ("arm64_32-apple-watchos8.0", "darwin"),
        ("x86_64-unknown-freebsd14.1", "freebsd"),
        ("aarch64-linux-android24", "android"),
        ("aarch64-unknown-linux-android24", "android"),
        ("x86_64-linux-unknown", "unknown"),
        ("aarch64-apple-none", "unknown"),
        ("wasm32-wasip1-threads", "wasi"),
    ] {
        module.set_triple(&TargetTriple::create(triple));
        assert_eq!(triple_str_os_family(triple), os, "{triple}");
        assert_eq!(target_is_linux(&module), os == "linux", "{triple}");
        assert_eq!(target_is_darwin(&module), os == "darwin", "{triple}");
        assert_eq!(target_is_windows(&module), os == "windows", "{triple}");
        assert_eq!(target_is_bsd(&module), os == "freebsd", "{triple}");
        assert_eq!(
            target_is_aarch64(&module),
            triple.starts_with("aarch64") || triple.starts_with("arm64")
        );
        if triple.starts_with("arm64_32-") {
            assert!(heap_floor(&module) < (1u64 << 32));
        }
    }
}
