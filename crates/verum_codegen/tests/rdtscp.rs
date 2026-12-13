//! Exercise target selection, runtime CPUID guards and the two-result LLVM instruction.
use verum_ast::cfg::TargetConfig;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, target_settings::TargetSettings};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, targets::FileType, values::AnyValue};
use verum_vbc::{
    ArchiveBuilder, Instruction, VbcModule,
    bytecode::{decode_instructions, jump_offsets_to_instr_indices},
    codegen::{CodegenConfig, VbcCodegen},
    instruction::TimeSubOpcode,
};

const X86: &str = "x86_64-unknown-linux-gnu";
const ARM: &str = "aarch64-unknown-linux-gnu";
fn module(extra: &str) -> VbcModule {
    let source = format!(r#"fn capture() -> (UInt64, UInt32) {{ @intrinsic("rdtscp") }} {extra}"#);
    let ast = Parser::new(&source).parse_module().unwrap();
    let config = CodegenConfig::default()
        .with_target(TargetConfig::for_target(X86))
        .with_strict_codegen();
    let module = VbcCodegen::with_config(config)
        .compile_module(&ast)
        .unwrap();
    let mut archive = ArchiveBuilder::new().with_compression();
    archive.add_module(&module.name, &module, &[]).unwrap();
    let mut m = archive.finish().load_module_by_index(0).unwrap();
    for f in &mut m.functions {
        let start = f.bytecode_offset as usize;
        let mut code =
            decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize]).unwrap();
        jump_offsets_to_instr_indices(&mut code);
        f.instructions = Some(code);
    }
    m
}
fn backend<'ctx>(context: &'ctx Context, target: &str) -> VbcToLlvmLowering<'ctx> {
    VbcToLlvmLowering::new(
        context,
        LoweringConfig::debug("counter")
            .with_debug_info(false)
            .with_target(target),
    )
}

#[test]
fn x86_output_checks_both_cpuid_leaves_and_reads_the_pair_once() {
    let m = module("");
    let c = Context::create();
    let mut llvm = backend(&c, X86);
    llvm.lower_module(&m).unwrap();
    llvm.module().verify().unwrap();
    let function = llvm.module().get_function("capture").expect("counter");
    let ir = function.print_to_string().to_string();
    assert_eq!(ir.matches("asm sideeffect \"cpuid\"").count(), 2, "{ir}");
    assert!(ir.contains("icmp uge") && ir.contains("134217728"), "{ir}");
    assert_eq!(ir.matches("@llvm.x86.rdtscp(").count(), 1, "{ir}");
    assert!(
        ir.contains("rdtscp_unsupported") && ir.contains("unreachable"),
        "{ir}"
    );
    assert!(
        ir.contains("extractvalue { i64, i32 }") && ir.contains("zext i32"),
        "{ir}"
    );
    assert!(
        !ir.contains("monotonic") && !ir.contains("readcyclecounter"),
        "{ir}"
    );
    let machine = TargetSettings::resolve(Some(X86), None, None)
        .unwrap()
        .machine()
        .unwrap();
    let assembly = machine
        .write_to_memory_buffer(llvm.module(), FileType::Assembly)
        .unwrap();
    let text = std::str::from_utf8(assembly.as_slice()).unwrap();
    assert!(
        text.lines()
            .any(|line| line.split_whitespace().next() == Some("rdtscp"))
    );
    assert!(
        text.lines()
            .any(|line| line.split_whitespace().next() == Some("cpuid"))
    );
}

#[test]
fn a_foreign_target_rejects_reachable_rdtscp_but_skips_an_unused_archived_function() {
    let c = Context::create();
    let m = module("fn main() -> Int { 42 }");
    let mut llvm = backend(&c, ARM);
    llvm.lower_module(&m).expect("no dependency on the counter");
    llvm.module().verify().unwrap();
    assert!(llvm.module().get_function("llvm.x86.rdtscp").is_none());
    let m = module("fn main() -> Int { let (ticks, tag) = capture(); tag as Int }");
    let error = backend(&c, ARM).lower_module(&m).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("RDTSCP requires an x86_64 target"),
        "{error}"
    );
}

#[test]
fn native_lowering_rechecks_version_and_exact_envelope_after_deserialization() {
    let c = Context::create();
    let mut old = module("");
    old.header.version_minor = verum_vbc::format::RDTSCP_VERSION - 1;
    let error = backend(&c, X86).lower_module(&old).unwrap_err();
    assert!(
        error.to_string().contains("RDTSCP requires VBC 2.141"),
        "{error}"
    );
    let mut bad = module("");
    let mut changed = 0;
    for op in bad
        .functions
        .iter_mut()
        .flat_map(|f| f.instructions.iter_mut().flatten())
    {
        if let Instruction::TimeExtended { sub_op, operands } = op
            && *sub_op == TimeSubOpcode::Rdtscp.to_byte()
        {
            operands.push(0);
            changed += 1;
        }
    }
    assert_eq!(changed, 1);
    let error = backend(&c, X86).lower_module(&bad).unwrap_err();
    assert!(error.to_string().contains("RDTSCP destination"), "{error}");
}
