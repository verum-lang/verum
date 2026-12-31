//! T6929. Exercise cell replay and the exact image supplied to the VM.
use super::*;
use verum_vbc::{jit::JitPolicy, typed_facts::ValueRep};

#[test]
fn mutable_initializer_replays_after_a_failed_binding() {
    let mut repl = Repl::new(Session::new(CompilerOptions::default()));
    repl.evaluate("fn repl_quotient(n: Int) -> Int { 84 / n }")
        .unwrap();
    repl.evaluate("let mut divisor = 1").unwrap();
    repl.evaluate("divisor += 1; assert(repl_quotient(divisor) == 42);")
        .unwrap();

    // A new cell replays the initializer, so divisor starts at one again.
    let err = repl
        .evaluate("let failed = repl_quotient(divisor - 1)")
        .unwrap_err();
    assert!(err.to_string().contains("DivisionByZero"), "{err:#}");
    repl.evaluate("assert(repl_quotient(divisor) == 84)")
        .unwrap();
}

#[test]
fn finalized_cell_facts_survive_admission_and_dispatch_preparation() {
    let repl = Repl::new(Session::new(CompilerOptions::default()));
    let source = repl.assemble_source(Some(
        "fn repl_double(n: Int) -> Int { n * 2 }\nassert(repl_double(21) == 42);",
    ));
    let mut image = repl.compile_cell_image(&source).unwrap();
    let count = image.module().functions.len();
    image.prepare_dispatch();
    let module = image.module();
    assert_eq!(module.functions.len(), count, "duplicate dispatch wrappers");
    let id = module.find_function_by_name("repl_double").unwrap();
    assert!(module.get_function(id).unwrap().instructions.is_none());
    module.typed_facts.verify_against(module).unwrap();
    let fact = module.typed_facts.get(id).expect("cell arithmetic body");
    assert_eq!(fact.param_reps.as_slice(), &[ValueRep::UnboxedI64]);
    assert_eq!(fact.return_rep, ValueRep::UnboxedI64);

    let session = Session::new(CompilerOptions {
        baseline_jit_policy: Some(JitPolicy::Disabled),
        ..Default::default()
    });
    let vm = session
        .instantiate_interpreter(
            image,
            InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                timeout_ms: 923,
                max_instructions: 271,
                ..InterpreterConfig::default()
            },
        )
        .unwrap();
    assert_eq!(vm.state.config.jit_policy, JitPolicy::Disabled);
    assert_eq!(vm.state.config.timeout_ms, 923);
    assert_eq!(vm.state.config.max_instructions, 271);
    assert!(vm.state.baseline_jit().is_none());
}

#[test]
fn opted_in_cell_returns_natively_or_has_a_host_refusal() {
    use std::{env, process::Command};
    use verum_vbc::jit::{CompiledScalarRegion, JitCompileError, exec_mem::ExecMemError};

    // Dispatch flags are cached for the process lifetime.
    const CHILD: &str = "VERUM_TEST_REPL_OPT_IN";
    const COMPLETE: &str = "<repl-opt-in-complete>";
    if env::var_os(CHILD).is_none() {
        let output = Command::new(env::current_exe().unwrap())
            .args([
                "--exact",
                "repl::image_tests::opted_in_cell_returns_natively_or_has_a_host_refusal",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .env("VERUM_BASELINE_JIT", "1")
            .env_remove("VERUM_TRACE_DEREF")
            .env_remove("VERUM_TRACE_PC")
            .env_remove("VERUM_TRAP_SELFREF")
            .output()
            .unwrap();
        let stdout = Text::from_utf8_lossy(&output.stdout);
        let stderr = Text::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success() && stdout.contains(COMPLETE),
            "{stdout}\n{stderr}"
        );
        eprint!("{stdout}");
        return;
    }

    let repl = Repl::new(Session::new(CompilerOptions::default()));
    let source = repl.assemble_source(Some(
        "fn repl_double(n: Int) -> Int { n * 2 }\nprintln(repl_double(21));",
    ));
    // In the very same process, an explicit denial wins over the opt-in.
    {
        let disabled = Repl::new(Session::new(CompilerOptions {
            baseline_jit_policy: Some(JitPolicy::Disabled),
            ..Default::default()
        }));
        let image = disabled.compile_cell_image(&source).unwrap();
        let vm = disabled.start_cell_vm(image).unwrap();
        assert_eq!(vm.state.config.jit_policy, JitPolicy::Disabled);
        assert!(vm.state.baseline_jit().is_none());
    }

    let image = repl.compile_cell_image(&source).unwrap();
    let module = image.module();
    let verum_vbc::module::EntryMain::Unique { index } = module.entry_main_for(None) else {
        panic!("expected one script entry")
    };
    let entry = module.functions[index].id;
    let double = module.find_function_by_name("repl_double").unwrap();
    let mut vm = repl.start_cell_vm(image).unwrap();
    assert_eq!(vm.state.config.jit_policy, JitPolicy::AllowNative);

    // Count only the script invocation, excluding global constructors.
    let cache = vm.state.baseline_jit().expect("admitted cell");
    assert!((double.0 as usize) < cache.verified_functions());
    let before = cache.live_frame_exits();
    vm.execute_function(entry).unwrap();
    assert_eq!(vm.state.get_stdout(), "42\n");
    let after = vm.state.baseline_jit().unwrap().live_frame_exits();
    if after.returned == before.returned {
        // Zero exits alone cannot distinguish host refusal from broken dispatch.
        // Ask the same verifier and host mapper about the cell's real callee.
        let module = vm.state.module();
        let refusal = CompiledScalarRegion::compile(
            JitPolicy::AllowNative,
            module,
            double,
            &module.typed_facts,
        )
        .err()
        .expect("executable scalar callee had no native return");
        assert!(
            matches!(
                &refusal,
                JitCompileError::ExecMem(
                    ExecMemError::UnsupportedTarget(_) | ExecMemError::HostPermissionDenied(_)
                )
            ),
            "{refusal}"
        );
        println!("{COMPLETE} scalar probe refused by host ({refusal})");
    } else {
        assert!(after.returned > before.returned);
        println!("{COMPLETE} returned={}", after.returned - before.returned);
    }
}

#[test]
fn cell_keeps_session_cancellation_and_diagnostics_with_native_permission() {
    use std::sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    };

    let cancel = Arc::new(AtomicBool::new(false));
    let repl = Repl::new(Session::new(CompilerOptions {
        baseline_jit_policy: Some(JitPolicy::AllowNative),
        runtime_diagnostics: true,
        cancel_flag: Some(cancel.clone()),
        ..Default::default()
    }));
    let source = repl.assemble_source(Some(
        "fn repl_double(n: Int) -> Int { n * 2 }\nprintln(repl_double(21));",
    ));
    let image = repl.compile_cell_image(&source).unwrap();
    let verum_vbc::module::EntryMain::Unique { index } = image.module().entry_main_for(None) else {
        panic!("expected one script entry")
    };
    let entry = image.module().functions[index].id;
    let mut vm = repl.start_cell_vm(image).unwrap();
    let config = &vm.state.config;
    assert!(Arc::ptr_eq(config.cancel_flag.as_ref().unwrap(), &cancel));
    assert_eq!(config.jit_policy, JitPolicy::AllowNative);
    assert_eq!((config.timeout_ms, config.max_instructions), (0, 0));
    vm.execute_function(entry).unwrap();
    assert_eq!(vm.state.get_stdout(), "42\n");
    assert!(vm.state.cbgr_report().is_some());
    let cache = vm.state.baseline_jit().expect("admitted cell");
    assert_eq!(cache.live_frame_exits(), Default::default());
    assert_eq!(cache.arena_code_bytes(), 0);
    drop(vm);

    let image = repl.compile_cell_image(&source).unwrap();
    cancel.store(true, Ordering::Relaxed);
    assert!(matches!(
        repl.start_cell_vm(image),
        Err(error) if error.to_string().contains("VBC execution cancelled")
    ));
}
