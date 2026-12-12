//! Control operations must survive declaration lowering and the VBC wire.
use std::sync::Arc;
use verum_common::List;
use verum_vbc::{
    ArchiveBuilder,
    bytecode::{decode_instruction, decode_instructions, encode_instruction},
    instruction::{Instruction as I, Reg},
    interpreter::{Interpreter, InterpreterError},
    intrinsics::registry::IntrinsicRegistry,
    module::{FunctionDescriptor, FunctionId, VbcModule},
    types::{CbgrTier, Mutability, TypeId, TypeRef},
};

fn program(instructions: &[I]) -> VbcModule {
    let mut module = VbcModule::new("probe".into());
    let mut main = FunctionDescriptor::new(module.intern_string("main"));
    for instruction in instructions {
        encode_instruction(instruction, &mut module.bytecode);
    }
    main.bytecode_length = module.bytecode.len() as u32;
    main.register_count = 132;
    module.add_function(main);
    module
}

fn read_member(module: &VbcModule) -> Result<VbcModule, verum_vbc::error::VbcError> {
    let mut builder = ArchiveBuilder::new().with_compression();
    builder.add_module("probe", module, &[])?;
    builder.finish().load_module_by_index(0)
}

#[test]
fn hints_advance_over_long_registers_without_reading_guest_memory() {
    let module = program(&[
        I::LoadTrue { dst: Reg(128) },
        I::Assume { cond: Reg(128) },
        I::LoadSmallI {
            dst: Reg(3),
            value: 0,
        },
        I::LoadSmallI {
            dst: Reg(130),
            value: 3,
        },
        I::Prefetch {
            addr: Reg(3),
            is_read: true,
            locality: Reg(130),
        },
        I::Prefetch {
            addr: Reg(130),
            is_read: false,
            locality: Reg(3),
        },
        I::Nop,
        I::LoadSmallI {
            dst: Reg(1),
            value: 42,
        },
        I::Ret { value: Reg(1) },
    ]);
    let member = read_member(&module).unwrap();
    let instructions = decode_instructions(&member.bytecode).unwrap();
    assert!(matches!(
        instructions[4],
        I::Prefetch {
            addr: Reg(3),
            locality: Reg(130),
            is_read: true
        }
    ));
    assert!(matches!(
        instructions[5],
        I::Prefetch {
            addr: Reg(130),
            locality: Reg(3),
            is_read: false
        }
    ));
    let result = Interpreter::new(Arc::new(member))
        .execute_function(FunctionId(0))
        .unwrap();
    assert_eq!(result.try_as_i64(), Some(42));
}

#[test]
fn traps_and_violated_assumptions_stop_outside_language_panic() {
    for (op, expected) in [
        (I::Trap, "trap"),
        (I::DebugTrap, "debugtrap"),
        (I::Assume { cond: Reg(1) }, "assume(false)"),
    ] {
        let member = read_member(&program(&[I::LoadFalse { dst: Reg(1) }, op, I::RetV])).unwrap();
        let error = Interpreter::new(Arc::new(member))
            .execute_function(FunctionId(0))
            .unwrap_err();
        assert!(
            matches!(error, InterpreterError::ControlTrap { operation, .. } if operation == expected),
            "{error:?}"
        );
    }
}

#[test]
fn malformed_streams_and_values_are_rejected() {
    for op in [
        I::Assume { cond: Reg(132) },
        I::Prefetch {
            addr: Reg(132),
            is_read: false,
            locality: Reg(1),
        },
        I::Prefetch {
            addr: Reg(0),
            is_read: true,
            locality: Reg(132),
        },
    ] {
        let m = program(&[op]);
        assert!(read_member(&m).is_err());
        assert!(decode_instruction(&m.bytecode[..m.bytecode.len() - 1], &mut 0).is_err());
    }
    let mut legacy = program(&[I::Trap]);
    legacy.header.version_minor = verum_vbc::format::CONTROL_HINTS_VERSION - 1;
    assert!(verum_vbc::validate::validate_module(&legacy).is_err());
    for op in [
        I::Assume { cond: Reg(0) },
        I::Prefetch {
            addr: Reg(0),
            is_read: false,
            locality: Reg(0),
        },
    ] {
        let m = program(&[
            I::LoadSmallI {
                dst: Reg(0),
                value: -1,
            },
            op,
            I::RetV,
        ]);
        let error = Interpreter::new(Arc::new(m))
            .execute_function(FunctionId(0))
            .unwrap_err();
        assert!(
            matches!(error, InterpreterError::InvalidBytecode { .. }),
            "{error:?}"
        );
    }
}

#[test]
fn registry_checks_the_whole_operand_contract() {
    let registry = IntrinsicRegistry::new();
    let accepts = |name, args: &[TypeRef], ret| {
        let op = registry.lookup(name).unwrap();
        op.opcode_signature_error(args.iter().map(Some), Some(&TypeRef::Concrete(ret)), |_| {
            None
        })
        .is_none()
    };
    let pointer = |mutability| TypeRef::Reference {
        inner: Box::new(TypeRef::Concrete(TypeId::U32)),
        mutability,
        tier: CbgrTier::Tier2,
    };
    assert!(accepts("nop", &[], TypeId::UNIT));
    assert!(accepts("trap", &[], TypeId::NEVER));
    assert!(!accepts("trap", &[], TypeId::UNIT));
    assert!(!accepts("debugtrap", &[], TypeId::NEVER));
    assert!(accepts(
        "assume",
        &[TypeRef::Concrete(TypeId::BOOL)],
        TypeId::UNIT
    ));
    assert!(!accepts(
        "assume",
        &[TypeRef::Concrete(TypeId::U32)],
        TypeId::UNIT
    ));
    for (name, access) in [
        ("prefetch_read", Mutability::Immutable),
        ("prefetch_write", Mutability::Mutable),
    ] {
        assert!(accepts(
            name,
            &[pointer(access), TypeRef::Concrete(TypeId::U32)],
            TypeId::UNIT
        ));
        assert!(!accepts(
            name,
            &[pointer(access), TypeRef::Concrete(TypeId::BOOL)],
            TypeId::UNIT
        ));
        assert!(!accepts(name, &[pointer(access)], TypeId::UNIT));
    }
    assert!(!accepts(
        "prefetch_write",
        &[
            pointer(Mutability::Immutable),
            TypeRef::Concrete(TypeId::U32)
        ],
        TypeId::UNIT
    ));
}

#[test]
#[cfg(feature = "codegen")]
fn actual_stdlib_control_declarations_select_registered_operations() {
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    let text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../core/intrinsics/control.vr"
    ));
    let mut ast = verum_fast_parser::Parser::new(text).parse_module().unwrap();
    let operations = [
        "trap",
        "debugtrap",
        "nop",
        "assume",
        "prefetch_read",
        "prefetch_write",
    ];
    ast.items.retain(|item| matches!(&item.kind,verum_ast::ItemKind::Function(f) if operations.contains(&f.name.name.as_str())));
    assert_eq!(ast.items.len(), operations.len());
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("core.intrinsics.control"));
    codegen.register_stdlib_intrinsics();
    codegen.collect_unit_declarations(&[&ast]).unwrap();
    codegen.resolve_pending_imports();
    codegen.compile_items_into_state(&ast).unwrap();
    let module = codegen.finalize_module_from_state().unwrap();
    let mut seen = List::new();
    for f in &module.functions {
        let name = module
            .get_string(f.name)
            .unwrap()
            .rsplit('.')
            .next()
            .unwrap();
        if !operations.contains(&name) {
            continue;
        }
        let start = f.bytecode_offset as usize;
        let body = decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize])
            .unwrap();
        assert!(
            !body.iter().any(|op| matches!(
                op,
                I::Panic { .. } | I::PanicValue { .. } | I::PanicAt { .. }
            )),
            "{name}: {body:?}"
        );
        assert!(
            body.iter().any(|op| matches!(
                (name, op),
                ("trap", I::Trap)
                    | ("debugtrap", I::DebugTrap)
                    | ("nop", I::Nop)
                    | ("assume", I::Assume { .. })
                    | ("prefetch_read", I::Prefetch { is_read: true, .. })
                    | ("prefetch_write", I::Prefetch { is_read: false, .. })
            )),
            "{name}: {body:?}"
        );
        seen.push(name);
    }
    for op in operations {
        assert!(seen.contains(&op), "{op}: {seen:?}");
    }
}
