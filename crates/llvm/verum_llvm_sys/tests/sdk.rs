//! Contract checks for the build-time SDK selector. No LLVM code is invoked.
#[path = "../../host_llvm.rs"]
pub mod host_llvm;

use host_llvm::*;
use std::path::PathBuf;

const HEADER: &str = r#"
#define LLVM_VERSION_MAJOR 23
#define LLVM_VERSION_MINOR 1
#define LLVM_VERSION_PATCH 8
#define LLVM_VERSION_STRING "23.1.8"
"#;

#[test]
fn release_commit_and_binding_version_are_one_contract() {
    let pin =
        format!("[llvm]\ntag = 'llvmorg-{RELEASE}'\ncommit = '{COMMIT}'\ntargets = ['X86']\n");
    check_pin(&pin, RELEASE).unwrap();
    for drift in [
        pin.replace("23.1.8", "23.1.9"),
        pin.replace(COMMIT, &"0".repeat(40)),
        pin.replace("commit", "notes"),
        pin.replace("targets", "notes"),
        pin.replace("['X86']", "[]"),
        pin.replace("['X86']", "['X86', 'X86']"),
        pin.replace("['X86']", "['X86', 1]"),
        pin.replace("[llvm]", "[other]"),
        format!("{pin}tag = 'llvmorg-{RELEASE}'\n"),
    ] {
        assert!(check_pin(&drift, RELEASE).is_err(), "accepted {drift:?}");
    }
    assert!(check_pin(&pin, "23.1.7").is_err());
}

#[test]
fn managed_and_external_sdk_target_sets_are_checked_independently() {
    let required = check_pin(include_str!("../../../../llvm/llvm.toml"), RELEASE).unwrap();
    assert_eq!(required.len(), 20);
    let all = required
        .iter()
        .map(|name| format!("LLVM_TARGET({name})\r\n"))
        .collect::<String>();
    let report = required
        .iter()
        .rev()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .join(" ");
    check_targets(Some(&required), &all, &report).unwrap();
    let small = "#ifndef LLVM_TARGET\r\n#endif\r\nLLVM_TARGET(X86)\r\nLLVM_TARGET(AVR)\r\n";
    check_targets(None, small, "AVR\tX86\r\n").unwrap();
    let error = check_targets(Some(&required), small, "AVR X86").unwrap_err();
    assert!(error.contains("llvm.toml") && error.contains("AMDGPU"));
    for bad in [
        "",
        "X86",
        "AVR X86 X86",
        "AVR x86",
        "AVR X86 Mips",
        "AVR X86!",
    ] {
        assert!(check_targets(None, small, bad).is_err(), "{bad:?}");
    }
    for bad in [
        "",
        "LLVM_TARGET(X86)",
        "LLVM_TARGET(X86) trailing",
        "LLVM_TARGET(X86)\nLLVM_TARGET(X86)",
    ] {
        assert!(check_targets(None, bad, "AVR X86").is_err(), "{bad:?}");
    }
}

#[test]
fn explicit_prefix_never_falls_back_to_the_workspace() {
    let base = std::env::current_dir().unwrap();
    let local = base.join("install");
    let external = base.join("external");
    assert_eq!(selected_prefix(&local, None).unwrap(), local);
    assert_eq!(
        selected_prefix(&local, Some(external.clone())).unwrap(),
        external
    );
    assert!(selected_prefix(&local, Some(PathBuf::from("relative"))).is_err());
    assert!(selected_prefix(&local, Some(PathBuf::new())).is_err());
}

#[test]
fn managed_build_root_tracks_the_build_script_contract() {
    let local = std::env::current_dir().unwrap();
    let external = local.join("sdk-build");
    assert_eq!(build_root(&local, None).unwrap(), local);
    assert_eq!(build_root(&local, Some(PathBuf::new())).unwrap(), local);
    assert_eq!(
        build_root(&local, Some(external.clone())).unwrap(),
        external
    );
    assert!(build_root(&local, Some(PathBuf::from("nested"))).is_err());
    assert!(build_root(&local, Some(local.ancestors().last().unwrap().to_owned())).is_err());
}

#[test]
fn distribution_stamp_is_mandatory_and_external_markers_are_verified() {
    let valid = format!("{COMMIT}\n");
    check_installation(RELEASE, HEADER, Some(&valid), true).unwrap();
    check_installation(RELEASE, HEADER, None, false).unwrap();
    assert!(check_installation(RELEASE, HEADER, None, true).is_err());
    for digest in [
        COMMIT.to_string(),
        format!("{valid}\n"),
        format!("{}\n", "a".repeat(40)),
    ] {
        assert!(check_installation(RELEASE, HEADER, Some(&digest), false).is_err());
    }
}

#[test]
fn rejects_incompatible_config_and_mixed_headers() {
    for version in ["", "23.1.8git", "23.1.7", "23.1.9", "24.0.0"] {
        assert!(check_installation(version, HEADER, None, false).is_err());
    }
    for header in [
        HEADER.replace("MAJOR 23", "MAJOR 22"),
        HEADER.replace("PATCH 8", "PATCH 7"),
        HEADER.replace("PATCH 8", "PATCH 8 + 1"),
        HEADER.replace("MINOR", "OTHER"),
        HEADER.replace(RELEASE, "23.1.8rc1"),
        HEADER.repeat(2),
    ] {
        assert!(check_installation(RELEASE, &header, None, false).is_err());
    }
}

#[test]
fn archives_use_the_host_conventions_and_reject_dynamic_libraries() {
    for archive in ["libLLVMCore.a", "LLVMCore.lib"] {
        assert_eq!(archive_name(archive), Some("LLVMCore"));
    }
    for other in [
        "lib.a",
        ".lib",
        "libLLVM.so",
        "LLVM.dylib",
        "libfoo/bar.a",
        "LLVM.dll",
    ] {
        assert_eq!(archive_name(other), None);
    }
}

#[test]
fn config_preserves_native_paths_and_framework_pairs() {
    use LinkInput::*;
    assert_eq!(config_words(r#""C:\Program Files\SDK\LLVMCore.lib" C:\Shared Tools\LLVMBitReader.lib LLVMSupport.lib"#).unwrap(),[
        r"C:\Program Files\SDK\LLVMCore.lib", r"C:\Shared Tools\LLVMBitReader.lib", "LLVMSupport.lib"
    ]);
    assert_eq!(system_inputs(r#"-L"C:\Shared Libraries" shell32.lib "C:\Program Files\Tools\z.a" -F "/System/Apple SDK" -framework CoreFoundation -framework Security -lm /A\ B/libxml2.2.dylib"#).unwrap(),[
        Search(r"C:\Shared Libraries".into()), Library("shell32.lib".into()), Library(r"C:\Program Files\Tools\z.a".into()),
        FrameworkSearch("/System/Apple SDK".into()),Framework("CoreFoundation".into()),Framework("Security".into()),
        Library("m".into()), Library("/A B/libxml2.2.dylib".into()),
    ]);
    assert_eq!(
        system_inputs(r"-LC:\Windows SDK\lib shell32.lib -L C:\Program Files\lib -lm").unwrap(),
        [
            Search(r"C:\Windows SDK\lib".into()),
            Library("shell32.lib".into()),
            Search(r"C:\Program Files\lib".into()),
            Library("m".into())
        ]
    );
    assert!(system_inputs("-framework -lSystem").is_err());
    assert!(config_words("libA.a \"missing").is_err());
    assert!(config_words("libA.a\ncargo:rustc-link-lib=test").is_err());
}

#[test]
fn managed_sdk_rejects_z3_and_external_sdk_requires_its_pinned_copy() {
    let enabled = format!("{HEADER}\n#define LLVM_WITH_Z3 1\n");
    let stamp = format!("{COMMIT}\n");
    assert!(check_installation(RELEASE, &enabled, Some(&stamp), true).is_err());
    check_installation(RELEASE, &enabled, None, false).unwrap();
    let header = "#define Z3_FULL_VERSION \"5.5.0.0\"\n";
    check_z3_header(header).unwrap();
    assert!(check_z3_header(&header.replace("5.5.0.0", "4.15.4.0")).is_err());
    assert!(check_z3_header(&header.repeat(2)).is_err());
    for name in [
        "z3",
        "libz3.a",
        "libz3.so.5.5",
        r"C:\External SDK\z3.lib",
        "/another/lib/libz3.dylib",
    ] {
        assert!(is_z3(name), "{name}");
    }
    for other in ["zstd", "libz3extra.so", "libz.3.a", "z3-tools"] {
        assert!(!is_z3(other));
    }
}

#[test]
fn z3_static_msvc_archive_cannot_bypass_the_sdk_version_check() {
    assert_eq!(z3_archive_stem(true), "libz3-static");
    assert_eq!(z3_archive_stem(false), "z3");
    let flags = r#""C:\External SDK\libz3-static.lib" -llibz3-static libz3.lib Z3-STATIC.LIB"#;
    let inputs = system_inputs(flags).unwrap();
    assert_eq!(inputs.len(), 4);
    for input in inputs {
        let LinkInput::Library(name) = input else {
            panic!("expected a library");
        };
        assert!(is_z3(&name), "{name}");
    }
    for name in [
        "z3-static-tools.lib",
        "libz3-staticx.lib",
        "other-z3-static.lib",
    ] {
        assert!(!is_z3(name), "{name}");
    }
}

#[test]
fn interpreter_ffi_requires_both_the_archive_and_the_sdk_setting() {
    let sdk = tempfile::tempdir().unwrap();
    let lib = sdk.path().join("lib");
    let config = lib.join("cmake/llvm/LLVMConfig.cmake");
    std::fs::create_dir_all(config.parent().unwrap()).unwrap();
    let flags = "-lm /external/lib/libz3.dylib -lz -lzstd -lxml2";
    let inputs = |list| sdk_system_inputs(&lib, &config_words(list).unwrap(), flags).unwrap();
    let selected = "/sdk/lib/libLLVMInterpreter.a libLLVMExecutionEngine.a libLLVMSupport.a";
    let original = system_inputs(flags).unwrap();
    assert_eq!(inputs(selected), original);
    for setting in [
        "set(LLVM_ENABLE_FFI OFF)",
        "# set(LLVM_ENABLE_FFI TRUE)",
        "set(OTHER_ENABLE_FFI TRUE)",
    ] {
        std::fs::write(&config, setting).unwrap();
        assert_eq!(inputs(selected), original);
    }
    std::fs::write(
        &config,
        "set(LLVM_ENABLE_FFI TRUE)\nif(LLVM_ENABLE_FFI)\n  find_package(FFI)\nendif()\n",
    )
    .unwrap();
    assert_eq!(
        inputs("libLLVMTableGen.a libLLVMSupport.a libLLVMDemangle.a"),
        original
    );
    assert_eq!(
        inputs("libLLVMInterpreterExtra.a libLLVMExecutionEngine.a"),
        original
    );
    assert_eq!(inputs("libLLVMInterpreter.a libffi.a"), original);
    let mut expected = original;
    expected.push(LinkInput::Library("ffi".into()));
    assert_eq!(inputs(selected), expected);
    assert_eq!(inputs("LLVMInterpreter.lib LLVMSupport.lib"), expected);
}

#[test]
fn interpreter_ffi_respects_explicit_system_libraries() {
    let sdk = tempfile::tempdir().unwrap();
    let lib = sdk.path().join("lib");
    let config = lib.join("cmake/llvm/LLVMConfig.cmake");
    std::fs::create_dir_all(config.parent().unwrap()).unwrap();
    std::fs::write(config, "set(LLVM_ENABLE_FFI ON)").unwrap();
    let archives = ["libLLVMInterpreter.a".into()];
    for flags in [
        "-lffi",
        "-l ffi",
        "-l:libffi.a",
        "/sdk/libffi.so.8.1",
        "/sdk/libffi.8.dylib",
        "/sdk/libffi.tbd",
        r#""C:\Program Files\ffi.lib""#,
    ] {
        assert_eq!(
            sdk_system_inputs(&lib, &archives, flags).unwrap(),
            system_inputs(flags).unwrap(),
            "{flags}"
        );
    }
    let flags = "-L /sdk/libffi -framework ffi -lffibackend";
    let mut expected = system_inputs(flags).unwrap();
    expected.push(LinkInput::Library("ffi".into()));
    assert_eq!(sdk_system_inputs(&lib, &archives, flags).unwrap(), expected);
}
