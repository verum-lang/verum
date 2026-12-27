//! The production interpreter entry shares capture, constructors and argv for
//! compiled/cache-loaded modules. No source-shaped substitute for execution.
use std::sync::Arc;
use verum_common::{CbgrViolationKind, List, Text};
use verum_compiler::{CompilationPipeline, CompilerOptions, Session};
use verum_vbc::{
    bytecode::encode_instruction,
    instruction::{Instruction, Reg},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    types::{TypeId, TypeRef},
};

fn add_function(module: &mut VbcModule, name: &str, body: &[Instruction]) -> FunctionId {
    let mut function = FunctionDescriptor::new(module.intern_string(name));
    function.id = FunctionId(module.functions.len() as u32);
    function.bytecode_offset = module.bytecode.len() as u32;
    function.register_count = 4;
    function.return_type = TypeRef::Concrete(TypeId::INT);
    for instruction in body {
        encode_instruction(instruction, &mut module.bytecode);
    }
    function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
    let id = function.id;
    module.add_function(function);
    id
}

fn module(failing_ctor: bool) -> Arc<VbcModule> {
    let mut module = VbcModule::new("runtime_report".into());
    add_function(
        &mut module,
        "main",
        &[
            Instruction::LoadSmallI {
                dst: Reg(0),
                value: 42,
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    if failing_ctor {
        let ctor = add_function(
            &mut module,
            "__tls_init_observed",
            &[
                Instruction::LoadSmallI {
                    dst: Reg(0),
                    value: 7,
                },
                Instruction::Ref {
                    dst: Reg(1),
                    src: Reg(0),
                },
                Instruction::DropRef { src: Reg(0) },
                Instruction::Deref {
                    dst: Reg(2),
                    ref_reg: Reg(1),
                },
                Instruction::Ret { value: Reg(2) },
            ],
        );
        module.global_ctors.push((ctor, 0));
    }
    Arc::new(module)
}

#[test]
fn runtime_capture_preserves_constructor_failures_with_and_without_arguments() {
    for args in [List::new(), [Text::from("argument")].into_iter().collect()] {
        let mut session = Session::new(CompilerOptions {
            runtime_diagnostics: true,
            ..Default::default()
        });
        let result = session.run_compiled_vbc(module(true), args, None);
        assert!(result.unwrap_err().to_string().contains("global_ctors"));
        assert!(session.take_compiled_vbc().is_none());
        let report = session.take_runtime_report().unwrap();
        assert!(!report.truncated);
        assert_eq!(report.events.len(), 1);
        assert_eq!(report.events[0].kind, CbgrViolationKind::GenerationMismatch);
        assert_eq!(
            report.events[0].function.as_deref(),
            Some("__tls_init_observed")
        );
        assert!(session.take_runtime_report().is_none());
    }
}

#[test]
fn new_requests_cannot_reuse_prior_observations() {
    let root = tempfile::tempdir().unwrap();
    let mut session = Session::new(CompilerOptions {
        input: root.path().join("missing.vr"),
        runtime_diagnostics: true,
        ..Default::default()
    });
    for count in [0, 2] {
        let args = (0..count).map(|_| Text::from("arg")).collect();
        session
            .run_compiled_vbc(module(false), args, None)
            .unwrap();
        assert_eq!(session.take_exit_code(), Some(42));
        let report = session.take_runtime_report().unwrap();
        assert!(report.events.is_empty());
        assert!(!report.truncated);
    }
    // The shared application-entry contract requires zero parameters.
    // Rejection before dispatch must not retain a previous successful report.
    session
        .run_compiled_vbc(module(false), List::new(), None)
        .unwrap();
    let mut invalid_entry = Arc::unwrap_or_clone(module(false));
    invalid_entry.functions[0].params.push(ParamDescriptor {
        type_ref: TypeRef::Concrete(TypeId::LIST),
        ..Default::default()
    });
    let error = session
        .run_compiled_vbc(Arc::new(invalid_entry), List::new(), None)
        .unwrap_err();
    assert!(error.to_string().contains("No main function"));
    assert_eq!(session.take_exit_code(), None);
    assert!(session.take_runtime_report().is_none());
    session
        .run_compiled_vbc(module(false), List::new(), None)
        .unwrap();
    assert!(
        CompilationPipeline::new(&mut session)
            .run_interpreter(List::new())
            .is_err()
    );
    assert_eq!(session.take_exit_code(), None);
    assert!(session.take_compiled_vbc().is_none());
    assert!(session.take_runtime_report().is_none());
    session
        .run_compiled_vbc(module(false), List::new(), None)
        .unwrap();
    assert!(
        CompilationPipeline::new(&mut session)
            .run_for_test()
            .is_err()
    );
    assert_eq!(session.take_exit_code(), None);
    assert!(session.take_compiled_vbc().is_none());
    assert!(session.take_runtime_report().is_none());
}

#[test]
fn actual_entry_retains_a_detached_task_failure_in_the_same_measurement_capture() {
    use verum_common::runtime_diagnostics::AsyncTaskStatus;
    use verum_vbc::RegRange;
    let mut module = VbcModule::new("detached".into());
    let selector = module.intern_string("missing_child_method").0;
    let child = add_function(&mut module, "child", &[
        Instruction::LoadSmallI { dst: Reg(0), value: 7 },
        Instruction::CallM { dst: Reg(1), receiver: Reg(0), method_id: selector, args: RegRange::new(Reg(0), 0) },
        Instruction::Ret { value: Reg(1) },
    ]);
    add_function(&mut module, "main", &[
        Instruction::Spawn { dst: Reg(1), func_id: child.0, lexical_types: Vec::new(), args: RegRange::new(Reg(0), 0) },
        Instruction::AsyncYield,
        Instruction::LoadSmallI { dst: Reg(0), value: 0 },
        Instruction::Ret { value: Reg(0) },
    ]);
    let mut session = Session::new(CompilerOptions { runtime_diagnostics: true, ..Default::default() });
    session.run_compiled_vbc(Arc::new(module), List::new(), None).unwrap();
    assert_eq!(session.take_exit_code(), Some(0));
    let report = session.take_runtime_measurements().unwrap();
    assert!(report.async_tasks.validate());
    assert_eq!(report.async_tasks.rows[0].status, AsyncTaskStatus::Failed);
    assert_eq!(report.async_tasks.rows[0].function.as_deref(), Some("child"));
    assert!(report.async_tasks.rows[0].error.as_deref().unwrap().contains("missing_child_method"));
    assert!(session.take_runtime_measurements().is_none());
}

#[test]
fn cached_program_reads_the_invocation_from_its_zero_argument_entry() {
    let src = r#"
        module application;
        @intrinsic("process_arg_count") fn count() -> Int;
        @intrinsic("process_arg_bytes") fn argument(index: Int) -> &[Byte];
        fn main() -> Int {
            if count() != 4 || argument(0).len() != 9 || argument(0)[0] != 115 as Byte { return 1; }
            if argument(1).len() != 0 || argument(2).len() != 2 || argument(2)[1] != 45 as Byte { return 2; }
            if argument(3).len() != 7 || argument(3)[0] != 102 as Byte { return 3; }
            73
        }
    "#;
    let source = verum_fast_parser::Parser::new(src).parse_module().unwrap();
    let module = verum_vbc::codegen::VbcCodegen::new().compile_module(&source).unwrap();
    let encoded = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&encoded).unwrap();
    let mut session = Session::new(CompilerOptions {
        input: "sample.vr".into(),
        ..Default::default()
    });
    let args = ["", "--", "file.vr"].map(Text::from).into_iter().collect();
    session.run_compiled_vbc(Arc::new(wire), args, None).unwrap();
    assert_eq!(session.take_exit_code(), Some(73));
}

#[test]
fn replay_binds_relative_library_resolution_to_the_invocation() {
    let root = tempfile::tempdir().unwrap();
    let source = root.path().join("src");
    std::fs::create_dir(&source).unwrap();
    let input = source.join("main.vr");
    std::fs::write(&input, "").unwrap();
    let mut original = module(false);
    Arc::make_mut(&mut original).source_dir = Some("previous-import-root".into());
    let bytes = verum_vbc::serialize::serialize_module(&original).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    assert!(wire.source_dir.is_none());
    for image in [Arc::new(wire), original.clone()] {
        let mut session = Session::new(CompilerOptions {
            input: input.clone(),
            ..Default::default()
        });
        session.run_compiled_vbc(image, List::new(), None).unwrap();
        let loaded = session.take_compiled_vbc().unwrap();
        assert_eq!(loaded.source_dir.as_deref(), source.to_str());
    }
    assert_eq!(original.source_dir.as_deref(), Some("previous-import-root"));
}

#[test]
fn compiled_replay_uses_the_requested_snapshot_and_preserves_anonymous_ambiguity() {
    let mut module = VbcModule::new("project".into());
    for (name, value) in [("app.first.main", 17), ("app.second.main", 42)] {
        add_function(
            &mut module,
            name,
            &[
                Instruction::LoadSmallI { dst: Reg(0), value },
                Instruction::Ret { value: Reg(0) },
            ],
        );
    }
    let module = Arc::new(module);
    let root = tempfile::tempdir().unwrap();
    std::fs::write(
        root.path().join("verum.toml"),
        "[cog]\nname=\"app\"\nversion=\"0.1.0\"\nedition=\"2026\"\n",
    )
    .unwrap();
    let input = root.path().join("first.vr");
    let mut session = Session::new(CompilerOptions {
        input: input.clone(),
        ..Default::default()
    });
    let error = session
        .run_compiled_vbc(module.clone(), List::new(), None)
        .unwrap_err();
    assert!(
        error.to_string().contains("ambiguous entry point"),
        "{error}"
    );
    for (header, code) in [("", 17), ("module app.second;", 42)] {
        let source = format!("{header}\nfn main() -> Int {{ {code} }}");
        let file = session.load_source_string(&source, input.clone()).unwrap();
        session
            .run_compiled_vbc(module.clone(), List::new(), Some(file))
            .unwrap();
        assert_eq!(session.take_exit_code(), Some(code));
    }
    for (source, diagnostic) in [
        ("module app.missing; fn main() {}", "No main function"),
        (
            "fn helper() {}",
            "No main function in the project entry source",
        ),
    ] {
        let file = session.load_source_string(source, input.clone()).unwrap();
        let error = session
            .run_compiled_vbc(module.clone(), List::new(), Some(file))
            .unwrap_err();
        assert!(error.to_string().contains(diagnostic), "{error}");
        assert_eq!(session.take_exit_code(), None);
    }
    let other = session
        .load_source_string("fn main() {}", root.path().join("second.vr"))
        .unwrap();
    let error = session
        .run_compiled_vbc(module, List::new(), Some(other))
        .unwrap_err();
    assert!(error.to_string().contains("requested source"), "{error}");
}

#[test]
fn pre_cancelled_application_never_enters_even_a_short_constructor() {
    use std::sync::atomic::{AtomicBool, Ordering};
    let cancel = Arc::new(AtomicBool::new(false));
    let mut session = Session::new(CompilerOptions {
        runtime_diagnostics: true,
        cancel_flag: Some(cancel.clone()),
        ..Default::default()
    });
    // Leave the last successful observation and exit code unconsumed.
    session.run_compiled_vbc(module(false), List::new(), None).unwrap();
    cancel.store(true, Ordering::Relaxed);
    let error = session.run_compiled_vbc(module(true), List::new(), None).unwrap_err();
    assert!(error.to_string().contains("cancelled"), "{error}");
    // CBGR issues a report only after dispatch. Even an empty report would
    // mean an instruction ran or the previous observation survived.
    assert!(session.take_runtime_measurements().is_none());
    assert_eq!(session.take_exit_code(), None);
    cancel.store(false, Ordering::Relaxed);
    let error = session.run_compiled_vbc(module(true), List::new(), None).unwrap_err();
    assert!(error.to_string().contains("global_ctors"), "{error}");
    assert_eq!(session.take_runtime_report().unwrap().events.len(), 1);
    session.run_compiled_vbc(module(false), List::new(), None).unwrap();
    assert_eq!(session.take_exit_code(), Some(42));
}

#[test]
#[cfg(feature = "aot")]
fn cached_execution_rechecks_machine_selection_before_constructors() {
    let mut session = Session::new(CompilerOptions {
        runtime_diagnostics: true,
        target_triple: Some("riscv32-unknown-elf".into()),
        target_cpu: Some("generic-rv32".into()),
        ..Default::default()
    });
    let original = session.execution_target().unwrap().unwrap();
    let cached = module(true);
    session.options_mut().target_cpu = Some("nonexistent-verum-cpu".into());
    assert!(session.declaration_layout().is_err());
    let error = session
        .run_compiled_vbc(cached.clone(), List::new(), None)
        .unwrap_err();
    assert!(
        error.to_string().contains("invalid CPU/features"),
        "{error}"
    );
    assert!(session.take_runtime_report().is_none());
    assert_eq!(session.take_exit_code(), None);

    session.options_mut().target_cpu = Some("generic-rv32".into());
    let error = session
        .run_compiled_vbc(cached, List::new(), None)
        .unwrap_err();
    assert!(error.to_string().contains("global_ctors"), "{error}");
    assert_eq!(session.take_runtime_report().unwrap().events.len(), 1);
    let restored = session.execution_target().unwrap().unwrap();
    assert!(!Arc::ptr_eq(&original, &restored));
    assert_eq!(original.layout, restored.layout);
}
