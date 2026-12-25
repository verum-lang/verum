//! RDTSCP must carry one hardware observation across both source spellings.
#![cfg(feature = "codegen")]
use verum_ast::{ItemKind, cfg::TargetConfig};
use verum_common::Shared;
use verum_fast_parser::Parser;
use verum_vbc::{
    ArchiveBuilder, FunctionId, Instruction, VbcModule,
    bytecode::{decode_instructions, encode_instruction},
    codegen::{CodegenConfig, CodegenError, VbcCodegen},
    instruction::{Reg, TimeSubOpcode},
    interpreter::{Interpreter, InterpreterError},
    module::FunctionDescriptor,
    target,
    types::{TypeId, TypeRef},
};

const X86: &str = "x86_64-unknown-linux-gnu";
const ARM: &str = "aarch64-apple-darwin";
fn generator(triple: &str) -> VbcCodegen {
    VbcCodegen::with_config(
        CodegenConfig::new("core")
            .with_target(TargetConfig::for_target(triple))
            .with_strict_codegen(),
    )
}
fn compile(triple: &str, source: &str) -> Result<VbcModule, CodegenError> {
    generator(triple).compile_module(&Parser::new(source).parse_module().expect("parse"))
}
fn reopen(module: &VbcModule) -> VbcModule {
    let mut archive = ArchiveBuilder::new().with_compression();
    archive.add_module(&module.name, module, &[]).unwrap();
    archive.finish().load_module_by_index(0).unwrap()
}

#[test]
fn actual_declarations_are_selected_by_architecture_and_share_one_opcode() {
    for (owner, source) in [
        (
            "core.intrinsics.platform",
            include_str!("../../../core/intrinsics/platform.vr"),
        ),
        (
            "core.intrinsics.lowlevel.x86_64",
            include_str!("../../../core/intrinsics/lowlevel/x86_64.vr"),
        ),
    ] {
        let mut ast = Parser::new(source).parse_module().expect("platform syntax");
        ast.items.retain(|item| {
            matches!(&item.kind, ItemKind::Module(_))
                || matches!(&item.kind, ItemKind::Function(f) if f.name.as_str() == "rdtscp")
        });
        let name = format!("{owner}.rdtscp");
        for triple in [ARM, "i686-unknown-linux-gnu", "riscv64-unknown-freebsd"] {
            let other = generator(triple).compile_module(&ast).unwrap();
            assert!(
                other.find_function_by_name(&name).is_none(),
                "{name} on {triple}"
            );
        }
        let module = generator(X86).compile_module(&ast).unwrap();
        for m in [&module, &reopen(&module)] {
            let id = m
                .find_function_by_name(&name)
                .expect("selected x86_64 declaration");
            let f = m.get_function(id).unwrap();
            let start = f.bytecode_offset as usize;
            let body = decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize])
                .unwrap();
            let mut selected = body.iter().filter(|op| {
                matches!(op, Instruction::TimeExtended { sub_op, .. }
                    if *sub_op == TimeSubOpcode::Rdtscp.to_byte())
            });
            let output = selected
                .next()
                .unwrap_or_else(|| panic!("{name}: {body:?}"))
                .intrinsic_result_type()
                .unwrap();
            assert!(selected.next().is_none());
            assert_eq!(
                output.1,
                TypeRef::Tuple(
                    [
                        TypeRef::Concrete(TypeId::U64),
                        TypeRef::Concrete(TypeId::U32)
                    ]
                    .into()
                )
            );
            assert!(!body.iter().any(|op| {
                matches!(op, Instruction::TimeExtended { sub_op, .. }
                    if *sub_op != TimeSubOpcode::Rdtscp.to_byte())
            }));
        }
    }
}

#[test]
fn cpu_and_target_checks_require_the_exact_architecture_leaf_and_bit() {
    assert!(!target::is_x86_64_target("aarch64-x86_64-linux-gnu"));
    assert!(!target::is_x86_64_target("i686-unknown-linux-gnu"));
    assert!(target::is_x86_64_target("x86_64-pc-windows-msvc"));
    assert!(!target::supports_rdtscp(|leaf| {
        assert_eq!(leaf, 0x8000_0000, "unsupported leaf was queried");
        (0x8000_0000, u32::MAX)
    }));
    for (edx, expected) in [
        (0, false),
        (1 << 26, false),
        (1 << 27, true),
        (u32::MAX ^ (1 << 27), false),
    ] {
        assert_eq!(
            target::supports_rdtscp(|leaf| match leaf {
                0x8000_0000 => (0x8000_0001, 0),
                0x8000_0001 => (u32::MAX, edx),
                _ => panic!("unexpected CPUID leaf"),
            }),
            expected
        );
    }
}

#[test]
fn bad_source_arity_and_swapped_or_truncated_tuple_fail() {
    for source in [
        r#"fn wrong() -> (UInt64, UInt32) { @intrinsic("rdtscp", 0) }"#,
        r#"fn wrong() -> UInt64 { @intrinsic("rdtscp") }"#,
        r#"@intrinsic("llvm.x86.rdtscp") fn wrong() -> (UInt32, UInt64);"#,
        r#"@intrinsic("llvm.x86.rdtscp") fn wrong(n: UInt32) -> (UInt64, UInt32);"#,
    ] {
        let error = compile(X86, source).expect_err("bad RDTSCP declaration");
        assert!(error.to_string().contains("rdtscp"), "{source}: {error}");
    }
    let source = r#"fn sample() -> (UInt64, UInt32) { @intrinsic("rdtscp") }"#;
    let error = compile(ARM, source).expect_err("foreign instruction");
    assert!(error.to_string().contains("x86_64"), "{error}");
}

fn program(operands: verum_common::List<u8>) -> VbcModule {
    let mut m = VbcModule::new("probe".into());
    let mut f = FunctionDescriptor::new(m.intern_string("probe"));
    f.return_type = target::rdtscp_result();
    for op in [
        Instruction::TimeExtended {
            sub_op: TimeSubOpcode::Rdtscp.to_byte(),
            operands: operands.into(),
        },
        Instruction::Ret { value: Reg(129) },
    ] {
        encode_instruction(&op, &mut m.bytecode);
    }
    f.bytecode_length = m.bytecode.len() as u32;
    f.register_count = 130;
    m.add_function(f);
    m.header.function_table_count = m.functions.len() as u32;
    m
}

#[test]
fn archive_and_vm_reject_old_missing_extra_noncanonical_or_out_of_range_operands() {
    let mut old = program([0x80, 129].into_iter().collect());
    verum_vbc::validate::validate_module(&old).expect("extended destination register");
    old.header.version_minor = verum_vbc::format::RDTSCP_VERSION - 1;
    let bad = [&[][..], &[0x80], &[1, 2], &[0x80, 1], &[0x80, 130]];
    for m in bad
        .into_iter()
        .map(|bytes| program(bytes.iter().copied().collect()))
        .chain([old])
    {
        assert!(verum_vbc::validate::validate_module(&m).is_err());
        let error = Interpreter::new(Shared::new(m).into_arc())
            .execute_function(FunctionId(0))
            .unwrap_err();
        assert!(
            matches!(
                error,
                InterpreterError::InvalidOperand { .. } | InterpreterError::InvalidBytecode { .. }
            ),
            "expected rejection before CPU inspection: {error}"
        );
    }
}

const SOURCE: &str = r#"
    module core.counter;
    @intrinsic("llvm.x86.rdtscp") fn read_pair() -> (UInt64, UInt32);
    fn stamp() -> UInt64 { let (ticks, tag) = read_pair(); ticks }
    fn auxiliary() -> UInt32 {
        let read: fn() -> (UInt64, UInt32) = read_pair;
        let (ticks, tag) = read();
        tag
    }
"#;

#[test]
fn direct_and_first_class_calls_obey_the_configured_execution_target() {
    let m = reopen(&compile(X86, SOURCE).unwrap());
    for name in ["core.counter.stamp", "core.counter.auxiliary"] {
        let id = m.find_function_by_name(name).unwrap();
        let mut vm = Interpreter::new(Shared::new(m.clone()).into_arc());
        vm.state.config.target_capabilities = Some(
            Shared::new(target::TargetCapabilities {
                triple: ARM.into(),
                max_atomic_bits: 64,
                layout: verum_vbc::target_layout::TargetLayout::VBC,
                features: Default::default(),
            })
            .into_arc(),
        );
        let error = vm.execute_function(id).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("RDTSCP requires an x86_64 target"),
            "{name}: {error}"
        );
    }
}

#[test]
fn local_execution_reads_hardware_or_refuses_an_unsupported_cpu() {
    let m = reopen(&compile(X86, SOURCE).unwrap());
    let stamp = m.find_function_by_name("core.counter.stamp").unwrap();
    let auxiliary = m.find_function_by_name("core.counter.auxiliary").unwrap();
    let mut vm = Interpreter::new(Shared::new(m).into_arc());
    #[cfg(target_arch = "x86_64")]
    {
        let supported = target::supports_rdtscp(|leaf| {
            // SAFETY: CPUID is guaranteed on x86_64.
            #[allow(unused_unsafe)]
            let data = unsafe { core::arch::x86_64::__cpuid(leaf) };
            (data.eax, data.edx)
        });
        if supported {
            let sample = || {
                let mut aux = 0u32;
                // SAFETY: the hardware feature was checked above and aux is writable.
                let ticks = unsafe { core::arch::x86_64::__rdtscp(&mut aux) };
                (ticks, aux)
            };
            // A migration can change TSC_AUX during a sample. Require one
            // bracket with the same tag on both sides and inside the VM.
            for _ in 0..32 {
                let (before, tag) = sample();
                let actual = vm.execute_function(stamp).unwrap().try_as_i64().unwrap() as u64;
                let observed = vm
                    .execute_function(auxiliary)
                    .unwrap()
                    .try_as_i64()
                    .unwrap();
                let (after, end_tag) = sample();
                if tag == end_tag
                    && i64::from(tag) == observed
                    && (before..=after).contains(&actual)
                {
                    return;
                }
            }
            panic!("neither bracketed TSC nor matching TSC_AUX obtained");
        }
    }
    for id in [stamp, auxiliary] {
        let error = vm.execute_function(id).unwrap_err();
        assert!(
            error.to_string().contains("RDTSCP") && error.to_string().contains("execution CPU"),
            "{error}"
        );
    }
}
