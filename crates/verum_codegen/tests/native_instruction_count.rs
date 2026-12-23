//! Native VBC instruction accounting must be opt-in at executable reachability,
//! including when the standard library contributes uncalled query functions.
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    Instruction as I, VbcModule, bytecode,
    deserialize::deserialize_module_validated,
    instruction::{BinaryIntOp, CbgrSubOpcode, Reg, RegRange, SysSubOpcode as Sys},
    module::{FunctionDescriptor, FunctionId},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

const CELL: &str = "__verum_vbc_instruction_count";
const REFS: [&str; 3] = [
    "__verum_vbc_tier0_refs",
    "__verum_vbc_tier1_refs",
    "__verum_vbc_tier2_refs",
];

fn query(op: Sys) -> I {
    I::SysExtended {
        sub_op: op as u8,
        operands: vec![if op == Sys::DebugResetInstructionCount {
            2
        } else {
            0
        }],
    }
}

fn append(module: &mut VbcModule, name: &str, body: &[I]) {
    let mut desc = FunctionDescriptor::new(module.intern_string(name));
    desc.id = FunctionId(module.functions.len() as u32);
    desc.return_type = TypeRef::Concrete(TypeId::INT);
    desc.register_count = 3;
    desc.instructions = Some(body.to_vec());
    desc.bytecode_offset = module.bytecode.len() as u32;
    let mut encoded = body.to_vec();
    bytecode::fixup_jump_offsets(&mut encoded);
    for op in &encoded {
        bytecode::encode_instruction(op, &mut module.bytecode);
    }
    desc.bytecode_length = module.bytecode.len() as u32 - desc.bytecode_offset;
    module.add_function(desc);
}

fn program(observed: bool) -> VbcModule {
    let mut module = VbcModule::new("native-counter".into());
    let load = I::LoadI {
        dst: Reg(0),
        value: 73,
    };
    let ret = I::Ret { value: Reg(0) };
    if observed {
        append(
            &mut module,
            "main",
            &[
                I::Nop,
                query(Sys::DebugResetInstructionCount),
                I::Call {
                    dst: Reg(1),
                    func_id: 1,
                    args: RegRange {
                        start: Reg(0),
                        count: 0,
                    },
                },
                query(Sys::DebugInstructionCount),
                ret.clone(),
            ],
        );
    } else {
        // A query in a dead block, and two other queries in a dead function.
        append(
            &mut module,
            "main",
            &[
                I::Jmp { offset: 2 },
                query(Sys::DebugInstructionCount),
                load.clone(),
                ret.clone(),
            ],
        );
        append(
            &mut module,
            "unused_library_query",
            &[
                query(Sys::DebugResetInstructionCount),
                query(Sys::DebugInstructionCount),
                ret.clone(),
            ],
        );
    }
    append(
        &mut module,
        "counted_child",
        &[I::Jmp { offset: 2 }, I::Nop, load, ret],
    );
    module
}

fn wire(module: &VbcModule) -> VbcModule {
    deserialize_module_validated(&serialize_module(module).unwrap()).unwrap()
}

#[test]
fn native_counter_is_scoped_to_executable_instructions_in_both_representations() {
    for observed in [false, true] {
        let direct = program(observed);
        let archived = wire(&direct);
        assert!(archived.functions.iter().all(|f| f.instructions.is_none()));
        for module in [&direct, &archived] {
            for target in ["aarch64-apple-darwin", "x86_64-unknown-linux-gnu"] {
                let context = Context::create();
                let mut backend = VbcToLlvmLowering::new(
                    &context,
                    LoweringConfig::debug("accounting")
                        .with_debug_info(false)
                        .with_target(target),
                );
                backend.lower_module(module).unwrap();
                let llvm = backend.module();
                llvm.verify().unwrap();
                assert!(REFS.iter().all(|name| llvm.get_global(name).is_none()));
                if !observed {
                    assert!(llvm.get_global(CELL).is_none(), "{target}");
                    continue;
                }
                let cell = llvm.get_global(CELL).expect("reachable read and reset");
                assert!(cell.is_thread_local());
                if target.contains("linux") {
                    assert_eq!(
                        cell.get_thread_local_mode(),
                        Some(verum_llvm::ThreadLocalMode::InitialExecTLSModel)
                    );
                }
                let main = llvm
                    .get_function("verum_main")
                    .unwrap()
                    .print_to_string()
                    .to_string();
                assert!(
                    main.contains("store i64 0, ptr @__verum_vbc_instruction_count"),
                    "{main}"
                );
                let child = llvm
                    .get_function("counted_child")
                    .unwrap()
                    .print_to_string()
                    .to_string();
                assert!(
                    !child.contains("memory(none)") && !child.contains("readnone"),
                    "{child}"
                );
                // The skipped Nop must not contribute an increment.
                assert_eq!(
                    child
                        .lines()
                        .filter(|line| line.contains("vbc_next") && line.contains(" = add i64 "))
                        .count(),
                    3,
                    "{child}"
                );
            }
        }
    }
}

#[test]
fn accounting_survives_a_checked_pure_function_call() {
    let mut ast = verum_fast_parser::Parser::new(
        r#"
        module accounting;
        pure fn counted_child() -> Int { 73 }
        public fn main() -> U64 {
            @vbc(DEBUG_RESET_INSTRUCTION_COUNT);
            let _ = counted_child();
            @vbc(DEBUG_INSTRUCTION_COUNT)
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let mut checker = verum_types::infer::TypeChecker::new();
    checker.set_current_module_path("accounting");
    checker.register_primitives();
    assert!(checker.prepare_module_declarations(&ast).is_empty());
    for item in &ast.items {
        checker.check_item(item).unwrap();
    }
    checker.commit_resolved_call_targets(&mut ast);
    let mut image = verum_vbc::codegen::VbcCodegen::with_config(
        verum_vbc::codegen::CodegenConfig::new("accounting"),
    )
    .compile_module(&ast)
    .unwrap();
    let child = image
        .find_function_by_name("accounting.counted_child")
        .unwrap();
    // Optimization hints are local to the compiler and do not survive
    // serialization. Exercise the lowering input with a checked hint,
    // and require serialization to accept the associated source evidence.
    let desc = image.get_function_mut(child).unwrap();
    let signature = desc.source_signature.as_ref().unwrap();
    assert!(signature.is_pure);
    assert_eq!(
        verum_ast::source_signature::pure_write_evidence(signature),
        Some(verum_ast::source_signature::PureWriteEvidence::Body)
    );
    desc.optimization_hints.is_pure = true;
    let _ = wire(&image);
    let context = Context::create();
    let mut backend = VbcToLlvmLowering::new(&context, LoweringConfig::new("accounting"));
    backend.lower_module(&image).unwrap();
    let llvm = backend.module();
    llvm.verify().unwrap();
    let function = llvm
        .get_functions()
        .find(|f| f.get_name().to_bytes().ends_with(b"counted_child"))
        .expect("lowered pure child");
    let ir = function.print_to_string().to_string();
    assert!(ir.contains(CELL), "{ir}");
    assert!(
        !ir.contains("memory(none)") && !ir.contains("readnone"),
        "{ir}"
    );
}

#[test]
fn native_counter_refuses_stale_version_and_invalid_destination() {
    let mut stale = program(true);
    stale.header.version_minor = verum_vbc::format::INSTRUCTION_COUNTER_VERSION - 1;
    let context = Context::create();
    let mut backend = VbcToLlvmLowering::new(&context, LoweringConfig::new("stale"));
    assert!(backend.lower_module(&stale).is_err());
    for bad in [vec![], vec![0x80], vec![0, 1]] {
        for index in [1usize, 3] {
            let mut malformed = program(true);
            let I::SysExtended { operands, .. } =
                &mut malformed.functions[0].instructions.as_mut().unwrap()[index]
            else {
                unreachable!()
            };
            *operands = bad.clone();
            let mut backend = VbcToLlvmLowering::new(&context, LoweringConfig::new("malformed"));
            assert!(backend.lower_module(&malformed).is_err());
        }
    }
}

#[cfg(target_os = "macos")]
#[test]
fn native_counter_resets_and_includes_nested_control_flow_and_the_read() {
    let result = source_image::execute_module(wire(&program(true)), |_| {});
    // Reset consumes the preceding Nop and itself. Then Call, Jmp, LoadI, Ret,
    // DebugInstructionCount. The final return happens after the observation.
    assert_eq!(result.status.code(), Some(5), "{result:?}");
}

fn reference_program(observed: bool) -> VbcModule {
    let mut module = VbcModule::new("native-borrows".into());
    let query = I::CbgrExtended {
        sub_op: CbgrSubOpcode::GetStats as u8,
        operands: vec![0],
    };
    let mut body = vec![
        I::LoadI {
            dst: Reg(0),
            value: 73,
        },
        I::Pack {
            dst: Reg(2),
            src_start: Reg(0),
            count: 1,
        },
        I::Ref {
            dst: Reg(1),
            src: Reg(0),
        },
        I::RefMut {
            dst: Reg(1),
            src: Reg(0),
        },
        I::RefLocal {
            dst: Reg(1),
            src: Reg(0),
        },
        I::RefObj {
            dst: Reg(1),
            src: Reg(2),
        },
        I::RefChecked {
            dst: Reg(1),
            src: Reg(0),
            mutable: false,
        },
        I::RefChecked {
            dst: Reg(1),
            src: Reg(0),
            mutable: true,
        },
        I::RefUnsafe {
            dst: Reg(1),
            src: Reg(0),
            mutable: false,
        },
        I::RefUnsafe {
            dst: Reg(1),
            src: Reg(0),
            mutable: true,
        },
        I::RefUnsafe {
            dst: Reg(1),
            src: Reg(0),
            mutable: false,
        },
        I::Jmp { offset: 2 },
        I::Ref {
            dst: Reg(1),
            src: Reg(0),
        },
    ];
    if observed {
        body.extend([
            I::Call {
                dst: Reg(3),
                func_id: 1,
                args: RegRange::new(Reg(0), 0),
            },
            I::Unpack {
                dst_start: Reg(0),
                tuple: Reg(3),
                count: 3,
            },
            // Base five gives a distinct process status for each permutation.
            I::LoadI {
                dst: Reg(3),
                value: 5,
            },
            I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(3),
            },
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(1),
            },
            I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(3),
            },
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(2),
            },
        ]);
    } else {
        // Both a dead block and an unselected library function mention GetStats.
        body.extend([I::Jmp { offset: 2 }, query.clone()]);
    }
    body.push(I::Ret { value: Reg(0) });
    append(&mut module, "main", &body);
    module.functions[0].register_count = 4;
    append(
        &mut module,
        "reference_counts",
        &[query, I::Ret { value: Reg(0) }],
    );
    module.functions[1].return_type = TypeRef::Tuple(vec![TypeRef::Concrete(TypeId::U64); 3]);
    module
}

#[test]
fn native_borrow_accounting_is_independent_and_requires_a_reachable_snapshot() {
    for observed in [false, true] {
        let direct = reference_program(observed);
        let archived = wire(&direct);
        for module in [&direct, &archived] {
            for target in ["aarch64-apple-darwin", "x86_64-unknown-linux-gnu"] {
                let context = Context::create();
                let mut backend = VbcToLlvmLowering::new(
                    &context,
                    LoweringConfig::debug("borrows")
                        .with_debug_info(false)
                        .with_target(target),
                );
                backend.lower_module(module).unwrap();
                let llvm = backend.module();
                llvm.verify().unwrap();
                assert!(llvm.get_global(CELL).is_none());
                let main = llvm
                    .get_function("verum_main")
                    .unwrap()
                    .print_to_string()
                    .to_string();
                for (name, expected) in REFS.into_iter().zip([4, 2, 3]) {
                    if !observed {
                        assert!(
                            llvm.get_global(name).is_none() && !main.contains(name),
                            "{main}"
                        );
                        continue;
                    }
                    let counter = llvm.get_global(name).expect("reachable reference count");
                    assert!(counter.is_thread_local());
                    let stores = main
                        .lines()
                        .filter(|line| line.contains("store i64") && line.contains(name));
                    assert_eq!(stores.count(), expected, "{main}");
                    let child = llvm
                        .get_function("reference_counts")
                        .unwrap()
                        .print_to_string()
                        .to_string();
                    assert!(
                        child
                            .lines()
                            .any(|line| line.contains("load i64") && line.contains(name)),
                        "{child}"
                    );
                }
            }
        }
    }
}

#[test]
fn native_reference_counts_reject_legacy_or_malformed_operations() {
    let context = Context::create();
    let mut stale = reference_program(true);
    stale.header.version_minor = verum_vbc::format::CBGR_STATS_VERSION - 1;
    let mut backend = VbcToLlvmLowering::new(&context, LoweringConfig::new("old"));
    assert!(backend.lower_module(&stale).is_err());
    for (sub_op, operands) in [
        (0x55, vec![0]),
        (0xff, vec![0]),
        (0x5a, vec![]),
        (0x5a, vec![0x80]),
        (0x5a, vec![0x80, 0]),
        (0x5a, vec![0, 1]),
        (0x5a, vec![3]),
    ] {
        let mut malformed = reference_program(true);
        malformed.functions[1].instructions.as_mut().unwrap()[0] =
            I::CbgrExtended { sub_op, operands };
        let mut backend = VbcToLlvmLowering::new(&context, LoweringConfig::new("bad"));
        assert!(backend.lower_module(&malformed).is_err(), "{sub_op:#04x}");
    }
}

#[cfg(target_os = "macos")]
#[test]
fn native_borrow_snapshot_crosses_the_call_boundary_in_tier_order() {
    let result = source_image::execute_module(wire(&reference_program(true)), |_| {});
    assert_eq!(
        result.status.code(),
        Some((4 * 5 + 2) * 5 + 3),
        "{result:?}"
    );
    source_image::run(
        r#"
        fn reference_counts() -> (U64, U64, U64) { @vbc(CBGR_GET_STATS) }
        fn main() -> Int {
            let (before, checked_before, manual_before) = reference_counts();
            let n = 73;
            let value: &checked Int = &checked n;
            let (after, checked_after, manual_after) = reference_counts();
            if after == before && checked_after == checked_before + 1 && manual_after == manual_before {
                *value
            } else { 0 }
        }
    "#,
    );
}
