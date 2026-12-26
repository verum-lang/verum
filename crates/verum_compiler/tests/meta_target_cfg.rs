//! Public evaluator coverage for platform queries before native code generation.
use verum_ast::MetaValue;
use verum_common::{List, Text};
use verum_compiler::{
    CompilerOptions, Session,
    meta::{MetaContext, MetaError, MetaExpr},
};

fn context(options: CompilerOptions) -> MetaContext {
    let mut ctx = MetaContext::with_using_clause(&["MetaRuntime".into(), "ProjectInfo".into()]);
    ctx.set_session_target(&Session::new(options));
    ctx
}

fn query(ctx: &mut MetaContext, name: &str) -> Result<MetaValue, MetaError> {
    ctx.eval_meta_expr(&MetaExpr::Call(name.into(), List::new()))
}

fn with_arg(ctx: &mut MetaContext, name: &str, arg: &str) -> Result<MetaValue, MetaError> {
    let args = [MetaExpr::Literal(MetaValue::Text(arg.into()))]
        .into_iter()
        .collect();
    ctx.eval_meta_expr(&MetaExpr::Call(name.into(), args))
}

#[test]
fn external_meta_inputs_exclude_only_the_observing_session_from_replay() {
    for name in ["is_ci", "asset_exists", "version_stamp"] {
        let session = Session::new(CompilerOptions::default());
        let other = Session::new(CompilerOptions::default());
        let mut ctx = MetaContext::with_all_contexts();
        ctx.set_session_target(&session);
        with_arg(&mut ctx, "text_len", "pure").unwrap();
        assert!(session.script_path_observations().is_some());
        let mut nested = ctx.clone();
        if name == "asset_exists" {
            with_arg(&mut nested, name, "optional.txt").unwrap();
        } else {
            query(&mut nested, name).unwrap();
        }
        assert!(session.script_path_observations().is_none(), "{name}");
        assert!(other.script_path_observations().is_some());
    }
}

#[test]
fn platform_queries_preserve_triples_and_use_normalized_session_axes() {
    for (triple, arch, os, bits, endian) in [
        ("avr-unknown-none", "avr", "none", 16, "little"),
        ("thumbv7em-none-eabihf", "thumbv7em", "none", 32, "little"),
        ("wasm32-unknown-unknown", "wasm32", "unknown", 32, "little"),
        ("bpfeb-unknown-none", "bpfeb", "none", 64, "big"),
        (
            "arm64_32-apple-watchos8.0",
            "arm64_32",
            "watchos",
            32,
            "little",
        ),
        (
            "aarch64-linux-android24",
            "aarch64",
            "android",
            64,
            "little",
        ),
        ("i686-unknown-linux-gnu", "x86", "linux", 32, "little"),
        (
            "x86_64-unknown-linux-gnux32",
            "x86_64",
            "linux",
            32,
            "little",
        ),
    ] {
        let mut ctx = context(CompilerOptions::default().with_target(triple));
        for (name, value) in [
            ("target_os", os),
            ("project_target_os", os),
            ("target_arch", arch),
            ("project_target_arch", arch),
            ("target_endian", endian),
            ("target_triple", triple),
        ] {
            assert_eq!(
                query(&mut ctx, name).unwrap(),
                MetaValue::Text(Text::from(value)),
                "{triple}: {name}"
            );
        }
        assert_eq!(
            query(&mut ctx, "target_pointer_width").unwrap(),
            MetaValue::Int(bits),
            "{triple}"
        );
    }
}

#[test]
fn invalid_targets_never_fall_back_to_the_host() {
    for triple in [
        "",
        "unknown",
        "mystery64-unknown-linux",
        "arm64_32-apple-watchos8..0",
    ] {
        let mut ctx = context(CompilerOptions::default().with_target(triple));
        for name in [
            "target_arch",
            "project_target_arch",
            "target_os",
            "project_target_os",
            "target_pointer_width",
            "target_endian",
            "target_triple",
        ] {
            assert!(
                matches!(query(&mut ctx,name),
                Err(MetaError::MetaEvaluationFailed{message}) if message.contains("unresolved target layout")),
                "{triple}: {name}"
            );
        }
    }
}

#[test]
#[cfg(feature = "aot")]
fn explicit_isa_uses_the_selected_machine_and_resets_between_sessions() {
    let make = |features: &str| {
        let mut options = CompilerOptions::default().with_target("riscv32-unknown-elf");
        options.target_cpu = Some("generic-rv32".into());
        options.target_features = Some(features.into());
        options.cfg_features.push("m".into());
        options
    };
    let mut ctx = context(make("-m"));
    for (flags, enabled) in [("-m", false), ("+m", true), ("-m", false)] {
        ctx.set_session_target(&Session::new(make(flags)));
        for _ in 0..2 {
            assert_eq!(
                with_arg(&mut ctx, "target_has_feature", "m").unwrap(),
                MetaValue::Bool(enabled)
            );
        }
    }
    ctx.set_session_target(&Session::new(make("+nonexistent-verum-feature")));
    assert!(matches!(
        with_arg(&mut ctx, "target_has_feature", "m"),
        Err(MetaError::MetaEvaluationFailed { .. })
    ));
}

#[test]
#[cfg(not(feature = "aot"))]
fn host_isa_is_unavailable_for_explicit_targets_and_cpu_requests() {
    let host = verum_ast::cfg::TargetConfig::host();
    let mut cpu = CompilerOptions::default();
    cpu.target_cpu = Some("generic".into());
    let mut features = CompilerOptions::default();
    features.target_features = Some("+sse2".into());
    features.cfg_features.push("sse2".into());
    for options in [
        cpu,
        features,
        CompilerOptions::default().with_target(host.to_string()),
        CompilerOptions::default().with_target("thumbv7em-none-eabihf"),
    ] {
        let mut ctx = context(options);
        assert!(matches!(with_arg(&mut ctx,"target_has_feature","sse2"),
            Err(MetaError::MetaEvaluationFailed{message}) if message.contains("verified CPU capabilities")));
    }
    let mut ctx = context(CompilerOptions::default());
    assert_eq!(
        with_arg(&mut ctx, "target_has_feature", "unknown_isa_feature").unwrap(),
        MetaValue::Bool(false)
    );
    ctx.target_config = verum_ast::cfg::TargetConfig::for_target("avr-unknown-none");
    assert!(matches!(
        with_arg(&mut ctx, "target_has_feature", "sse2"),
        Err(MetaError::MetaEvaluationFailed { .. })
    ));
}

#[test]
fn queries_preserve_project_overrides_and_require_declared_contexts() {
    let session = Session::new(CompilerOptions::default().with_target("avr-unknown-none"));
    let mut denied = MetaContext::new();
    denied.set_session_target(&session);
    for name in ["target_os", "project_target_os"] {
        assert!(matches!(
            query(&mut denied, name),
            Err(MetaError::MissingContext { .. })
        ));
    }
    let mut ctx = context(CompilerOptions::default().with_target("avr-unknown-none"));
    ctx.project_info.target_arch = "project-arch".into();
    assert_eq!(
        query(&mut ctx, "project_target_arch").unwrap(),
        MetaValue::Text("project-arch".into())
    );
    assert_eq!(
        query(&mut ctx, "target_arch").unwrap(),
        MetaValue::Text("avr".into())
    );
    assert!(matches!(
        with_arg(&mut ctx, "target_arch", "extra"),
        Err(MetaError::ArityMismatch {
            expected: 0,
            got: 1
        })
    ));
}

#[test]
#[cfg(feature = "aot")]
fn a_bound_meta_context_keeps_the_original_machine_until_rebound() {
    use std::sync::Arc;
    let mut options = CompilerOptions::default().with_target("riscv32-unknown-elf");
    options.target_cpu = Some("generic-rv32".into());
    options.target_features = Some("+m".into());
    let mut session = Session::new(options);
    let mut ctx = MetaContext::with_using_clause(&["MetaRuntime".into()]);
    ctx.set_session_target(&session);
    let query_m = |ctx: &mut MetaContext| with_arg(ctx, "target_has_feature", "m");
    assert_eq!(query_m(&mut ctx).unwrap(), MetaValue::Bool(true));

    // Only the bound context can keep this exact allocation alive across
    // options_mut. Equal answers from two independently resolved machines fail.
    let original = Arc::downgrade(&session.execution_target().unwrap().unwrap());
    session.options_mut().target_features = Some("-m".into());
    assert!(original.upgrade().is_some());
    assert!(
        !session
            .execution_target()
            .unwrap()
            .unwrap()
            .has_feature("m")
    );
    assert_eq!(query_m(&mut ctx).unwrap(), MetaValue::Bool(true));
    ctx.set_session_target(&session);
    assert!(original.upgrade().is_none());
    assert_eq!(query_m(&mut ctx).unwrap(), MetaValue::Bool(false));

    // A warm ISA lookup cannot override a manually supplied, inconsistent cfg.
    ctx.target_config.target_arch = "arm".into();
    assert!(matches!(
        query_m(&mut ctx),
        Err(MetaError::MetaEvaluationFailed { .. })
    ));
}
