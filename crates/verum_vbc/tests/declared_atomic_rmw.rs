//! Preserve the pointee's width and value while changing exactly one atomic cell.
use std::sync::Arc;
use verum_common::List;
use verum_vbc::{
    ArchiveBuilder, Value,
    atomic_rmw::{self, Cell},
    bytecode::{decode_instruction, encode_instruction},
    format::{DECLARED_ATOMIC_RMW_VERSION, VERSION_MINOR},
    instruction::{AtomicRmwOp as Op, CbgrSubOpcode, Instruction as I, Reg, SyncSubOpcode},
    interpreter::Interpreter,
    intrinsics::{
        expand::expand_intrinsic_wrapper,
        lookup_intrinsic,
        registry::{CodegenStrategy, InlineSequenceId},
    },
    module::{FunctionDescriptor, FunctionId, VbcModule},
    types::TypeId,
};

const OPS: [(&str, Op); 11] = [
    ("add", Op::Add),
    ("sub", Op::Sub),
    ("and", Op::And),
    ("or", Op::Or),
    ("xor", Op::Xor),
    ("xchg", Op::Xchg),
    ("max", Op::Max),
    ("min", Op::Min),
    ("umax", Op::UMax),
    ("umin", Op::UMin),
    ("nand", Op::Nand),
];

fn program(body: &[I]) -> VbcModule {
    let mut m = VbcModule::new("probe".into());
    let mut f = FunctionDescriptor::new(m.intern_string("probe"));
    for instruction in body {
        encode_instruction(instruction, &mut m.bytecode);
    }
    f.bytecode_length = m.bytecode.len() as u32;
    f.register_count = 132;
    m.add_function(f);
    m
}

fn member(m: &VbcModule) -> Result<VbcModule, verum_vbc::error::VbcError> {
    let mut builder = ArchiveBuilder::new().with_compression();
    builder.add_module(&m.name, m, &[])?;
    builder.finish().load_module_by_index(0)
}

fn rmw(op: Op, ty: TypeId) -> I {
    let cell = Cell::for_scalar(op, ty).unwrap();
    op.encode(Reg(129), Reg(0), Reg(1), cell.wire())
}

#[test]
fn registry_owns_the_operation_and_requires_a_pointee() {
    for (byte, (name, op)) in OPS.into_iter().enumerate() {
        let key = format!("atomicrmw_{name}");
        let entry = lookup_intrinsic(&key).unwrap().intrinsic;
        assert_eq!(entry.name, key);
        assert_eq!(entry.param_count, 3);
        assert_eq!(entry.return_count, 1);
        assert!(matches!(entry.strategy,
            CodegenStrategy::InlineSequence(InlineSequenceId::DeclaredAtomicRmw(actual)) if actual == op));
        assert!(expand_intrinsic_wrapper(entry).is_none());
        assert_eq!(op.to_byte() as usize, byte);
        assert_eq!(Op::from_byte(byte as u8), Some(op));
        for ty in [
            TypeId::UNIT,
            TypeId::CHAR,
            TypeId::FLOAT,
            TypeId::U128,
            TypeId(70001),
        ] {
            assert!(Cell::for_scalar(op, ty).is_none());
        }
        assert_eq!(Cell::for_scalar(op, TypeId::BOOL).is_some(), op == Op::Xchg);
    }
}

fn check_legacy_envelope(instruction: I, accepted: bool) {
    use verum_vbc::{error::VbcError, validate::validate_module};

    // add_function edits the in-memory table. Its serialized count only
    // becomes authoritative after publication. Start with a validated member
    // and change exactly the version so malformed headers cannot pass as a
    // successful negative control.
    let mut m = member(&program(&[instruction, I::RetV])).unwrap();
    validate_module(&m).expect("current member must validate before changing its version");
    m.header.version_minor = DECLARED_ATOMIC_RMW_VERSION - 1;
    let result = validate_module(&m);
    if accepted {
        result.expect("legacy integer RMW must still validate");
    } else {
        assert!(
            matches!(&result,
                Err(VbcError::InvalidInstructionEncoding { reason, .. })
                    if reason.contains("atomic RMW operation or cell requires VBC")
            ),
            "unexpected rejection: {result:?}"
        );
    }
}

#[test]
fn wire_validates_every_operand_including_version_and_register_bounds() {
    let old = DECLARED_ATOMIC_RMW_VERSION - 1;
    for (_, op) in OPS {
        for width in [1, 2, 4, 8] {
            let ins = op.encode(Reg(129), Reg(130), Reg(131), width);
            let I::SyncExtended { operands, .. } = &ins else {
                unreachable!()
            };
            let decoded = atomic_rmw::decode(operands, VERSION_MINOR).unwrap();
            assert_eq!(
                (
                    decoded.dst,
                    decoded.ptr,
                    decoded.value,
                    decoded.op,
                    decoded.cell.width()
                ),
                (Reg(129), Reg(130), Reg(131), op, width)
            );
            assert_eq!(atomic_rmw::decode(operands, old).is_ok(), op.to_byte() <= 5);
            check_legacy_envelope(ins, op.to_byte() <= 5);
        }
    }
    for bytes in [
        &[0, 1, 2, 0][..],
        &[0, 1, 2, 0, 0],
        &[0, 1, 2, 0, 3],
        &[0, 1, 2, 0, 9],
        &[0, 1, 2, 0, 0x88],
        &[0, 1, 2, 0, 0x41],
        &[0, 1, 2, 11, 8],
        &[0, 1, 2, 255, 1],
        &[0, 1, 2, 0, 1, 0],
        &[0x80, 0, 1, 2, 0, 1],
        &[0xc0, 0, 1, 2, 0, 1],
    ] {
        let ins = I::SyncExtended {
            sub_op: SyncSubOpcode::AtomicRmw as u8,
            operands: bytes.into(),
        };
        let m = program(&[ins, I::RetV]);
        assert!(
            decode_instruction(&m.bytecode, &mut 0).is_err(),
            "{bytes:?}"
        );
        assert!(member(&m).is_err(), "{bytes:?}");
    }
    for regs in [[132, 1, 2], [0, 132, 2], [0, 1, 132]] {
        let [dst, ptr, val] = regs.map(Reg);
        assert!(member(&program(&[Op::Nand.encode(dst, ptr, val, 1), I::RetV])).is_err());
    }
    for ty in [TypeId::I8, TypeId::I16, TypeId::I32] {
        check_legacy_envelope(rmw(Op::Add, ty), false);
    }
    check_legacy_envelope(rmw(Op::Xchg, TypeId::BOOL), false);
}

#[repr(align(8))]
struct Guarded([u8; 24]);

impl Guarded {
    fn new(width: u8, value: i64) -> Self {
        let mut bytes = [0xa5; 24];
        let data = value.to_ne_bytes();
        let n = usize::from(width);
        let start = if cfg!(target_endian = "little") {
            0
        } else {
            8 - n
        };
        bytes[8..8 + n].copy_from_slice(&data[start..start + n]);
        Self(bytes)
    }
    fn address(&mut self) -> Value {
        Value::from_ptr(self.0[8..].as_mut_ptr())
    }
}

#[test]
fn old_value_and_neighbours_survive_all_machine_widths() {
    for (ty, width) in [
        (TypeId::U8, 1),
        (TypeId::U16, 2),
        (TypeId::U32, 4),
        (TypeId::U64, 8),
    ] {
        let mask = (u64::MAX >> (64 - 8 * width)) as i64;
        // The all-ones operand denotes -1 in signed comparisons and the
        // greatest integer of the width in unsigned comparisons.
        for (op, next) in [
            (Op::Max, 1),
            (Op::Min, mask),
            (Op::UMax, mask),
            (Op::UMin, 1),
            (Op::Nand, mask ^ 1),
            (Op::Xchg, 1),
            (Op::Add, 0),
            (Op::Sub, mask - 1),
            (Op::And, 1),
            (Op::Or, mask),
            (Op::Xor, mask ^ 1),
        ] {
            let mut memory = Guarded::new(width, mask);
            let m = member(&program(&[rmw(op, ty), I::Ret { value: Reg(129) }])).unwrap();
            let result = Interpreter::new(m.into())
                .execute_function_with_args(FunctionId(0), &[memory.address(), Value::from_i64(1)])
                .unwrap();
            assert_eq!(result.try_as_i64(), Some(mask), "{op:?}/{ty:?}");
            assert_eq!(memory.0, Guarded::new(width, next).0, "{op:?}/{ty:?}");
        }
    }
}

#[test]
fn managed_signed_updates_restore_a_complete_tagged_value() {
    for (op, ty, initial, incoming, next) in [
        (Op::Max, TypeId::I8, -1, 1, 1),
        (Op::Min, TypeId::I16, 1, -1, -1),
        (Op::UMin, TypeId::I32, -1, 1, 1),
        (Op::UMax, TypeId::I8, 1, -1, -1),
        (Op::Nand, TypeId::I16, 0, 1, -1),
        (Op::Add, TypeId::I8, 127, 1, -128),
        (Op::Min, TypeId::INT, 1, i64::MIN, i64::MIN),
    ] {
        let ins = I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefField as u8,
            operands: [0, 2, 1].into(),
        };
        let m = member(&program(&[ins, rmw(op, ty), I::Ret { value: Reg(129) }])).unwrap();
        let mut vm = Interpreter::new(m.into());
        let owner = vm.state.heap.alloc(TypeId(70001), 24).unwrap();
        let slots = owner.data_ptr().cast::<Value>();
        // SAFETY: this new live object holds exactly three complete Value slots.
        unsafe {
            slots.write(Value::from_i64(21));
            slots.add(1).write(Value::from_i64(initial));
            slots.add(2).write(Value::from_i64(23));
        }
        let old = vm
            .execute_function_with_args(
                FunctionId(0),
                &[
                    Value::from_i64(0),
                    Value::from_i64(incoming),
                    Value::from_ptr(owner.as_ptr()),
                ],
            )
            .unwrap();
        let shift = 64 - 8 * Cell::for_scalar(op, ty).unwrap().width();
        assert_eq!(
            old.try_as_i64(),
            Some(((initial as u64) << shift >> shift) as i64)
        );
        // SAFETY: owner is live, and the synchronous update has completed.
        let after = unsafe { std::slice::from_raw_parts(slots, 3) };
        assert_eq!(
            after
                .iter()
                .map(Value::as_i64)
                .collect::<List<_>>()
                .as_slice(),
            &[21, next, 23]
        );
    }
}

#[test]
fn concurrent_nand_keeps_every_predecessor_under_contention() {
    use std::sync::atomic::{AtomicU16, Ordering};
    let word = Arc::new(AtomicU16::new(0));
    let m = Arc::new(
        member(&program(&[
            rmw(Op::Nand, TypeId::U16),
            I::Ret { value: Reg(129) },
        ]))
        .unwrap(),
    );
    // NAND with all ones toggles every bit. Exactly half the invocations
    // must see the previous state set, regardless of thread interleaving.
    let mut workers = List::new();
    for _ in 0..4 {
        let word = word.clone();
        let m = m.clone();
        workers.push(std::thread::spawn(move || {
            let mut vm = Interpreter::new(m);
            let mut ones = 0;
            for _ in 0..101 {
                let old = vm
                    .execute_function_with_args(
                        FunctionId(0),
                        &[Value::from_ptr(word.as_ptr()), Value::from_i64(65535)],
                    )
                    .unwrap();
                match old.as_i64() {
                    65535 => ones += 1,
                    0 => {}
                    other => panic!("torn value {other}"),
                }
            }
            ones
        }));
    }
    assert_eq!(
        workers
            .into_iter()
            .map(|t| t.join().unwrap())
            .sum::<usize>(),
        202
    );
    assert_eq!(word.load(Ordering::SeqCst), 0);
}

#[cfg(feature = "codegen")]
mod source {
    use super::*;
    use verum_vbc::{
        bytecode::decode_instructions,
        codegen::{CodegenConfig, VbcCodegen},
        instruction::LayoutProperty,
    };

    #[test]
    fn published_wrappers_carry_a_checked_scalar_witness_in_the_archive() {
        let text = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../core/intrinsics/atomic.vr"
        ));
        let mut ast = verum_fast_parser::Parser::new(text).parse_module().unwrap();
        ast.items.retain(|item| match &item.kind {
            verum_ast::ItemKind::Function(f) => OPS
                .iter()
                .any(|(suffix, _)| f.name.name.as_str().strip_prefix("atomic_") == Some(*suffix)),
            verum_ast::ItemKind::Type(t) => t.name.name.as_str() == "MemoryOrder",
            _ => false,
        });
        assert_eq!(ast.items.len(), OPS.len() + 1);
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("core.intrinsics.atomic"));
        codegen.register_stdlib_intrinsics();
        codegen.collect_unit_declarations(&[&ast]).unwrap();
        codegen.resolve_pending_imports();
        codegen.compile_items_into_state(&ast).unwrap();
        let m = member(&codegen.finalize_module_from_state().unwrap()).unwrap();
        for (suffix, op) in OPS {
            let name = format!("atomic_{suffix}");
            let f = m
                .functions
                .iter()
                .find(|f| {
                    m.get_string(f.name).and_then(|s| s.rsplit('.').next()) == Some(name.as_str())
                })
                .unwrap();
            let start = f.bytecode_offset as usize;
            let body = decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize])
                .unwrap();
            let mut cells = List::new();
            for ins in &body {
                match ins {
                    I::SyncExtended { sub_op, operands }
                        if *sub_op == SyncSubOpcode::AtomicRmw as u8 =>
                    {
                        let decoded = atomic_rmw::decode(operands, m.header.version_minor).unwrap();
                        assert_eq!(decoded.op, op);
                        cells.push(decoded.cell);
                    }
                    I::Panic { .. }
                    | I::PanicAt { .. }
                    | I::PanicValue { .. }
                    | I::AtomicCas { .. }
                    | I::AtomicLoad { .. }
                    | I::AtomicStore { .. } => panic!("incorrect body for {name}: {ins:?}"),
                    _ => {}
                }
            }
            assert!(
                body.iter().any(|i| matches!(
                    i,
                    I::TypeLayout {
                        property: LayoutProperty::NativeScalarType,
                        ..
                    }
                )),
                "{name}: {body:?}"
            );
            for id in [
                TypeId::U8,
                TypeId::I8,
                TypeId::U16,
                TypeId::I16,
                TypeId::U32,
                TypeId::I32,
                TypeId::U64,
                TypeId::INT,
            ] {
                assert!(
                    cells.contains(&Cell::for_scalar(op, id).unwrap()),
                    "{name}: {id:?}"
                );
            }
            assert_eq!(cells.len(), if op == Op::Xchg { 9 } else { 8 });
        }
    }

    fn compile(text: &str) -> Result<VbcModule, verum_common::Text> {
        let ast = verum_fast_parser::Parser::new(text).parse_module().unwrap();
        let mut c = VbcCodegen::with_config(CodegenConfig::new("probe"));
        c.register_stdlib_intrinsics();
        c.compile_module(&ast).map_err(|e| format!("{e}").into())
    }

    #[test]
    fn direct_and_forwarded_aliases_keep_comparison_distinct_from_return_sign() {
        let m = compile(r#"
            type Narrow is Int16;
            fn update<T>(p: &mut T, x: T, order: UInt8) -> T { @intrinsic("atomicrmw_umax", p, x, order) }
            fn forward<U>(p: &mut U, x: U, order: UInt8) -> U { update<U>(p, x, order) }
            fn narrow(p: &mut Narrow, x: Narrow, order: UInt8) -> Narrow { forward<Narrow>(p, x, order) }
            fn direct(p: &mut Int8, x: Int8, order: UInt8) -> Int8 { @intrinsic("atomicrmw_min", p, x, order) }
            fn signed(p: &mut Int32, x: Int32, order: UInt8) -> Int32 { update<Int32>(p, x, order) }
            fn unsigned(p: &mut UInt8, x: UInt8, order: UInt8) -> UInt8 { @intrinsic("atomicrmw_max", p, x, order) }
            fn flag(p: &mut Bool, x: Bool, order: UInt8) -> Bool { @intrinsic("atomicrmw_xchg", p, x, order) }
        "#).unwrap();
        for m in [member(&m).unwrap(), m] {
            let mut vm = Interpreter::new(m.into());
            for (name, width, old, next) in [
                ("narrow", 2, -1, -1),
                ("direct", 1, -1, -1),
                ("signed", 4, -1, -1),
                ("unsigned", 1, 255, 1),
            ] {
                let id = vm
                    .state
                    .module
                    .find_function_by_name(&format!("probe.{name}"))
                    .unwrap();
                for order in 0..=4 {
                    let mut cell = Guarded::new(width, old);
                    let result = vm
                        .execute_function_with_args(
                            id,
                            &[cell.address(), Value::from_i64(1), Value::from_i64(order)],
                        )
                        .unwrap();
                    assert_eq!(result.try_as_i64(), Some(old), "{name}/{order}");
                    assert_eq!(cell.0, Guarded::new(width, next).0, "{name}/{order}");
                }
            }
            let id = vm.state.module.find_function_by_name("probe.flag").unwrap();
            let mut cell = Guarded::new(1, 1);
            let result = vm
                .execute_function_with_args(
                    id,
                    &[cell.address(), Value::from_bool(false), Value::from_i64(4)],
                )
                .unwrap();
            assert_eq!(result.try_as_bool(), Some(true));
            assert_eq!(cell.0, Guarded::new(1, 0).0);
        }
    }

    #[test]
    fn reject_missing_readonly_noninteger_and_mismatched_declarations() {
        for text in [
            r#"fn bad(p: Int, x: Int) -> Int { @intrinsic("atomicrmw_add", p, x, 4) }"#,
            r#"fn bad(p: &Int, x: Int) -> Int { @intrinsic("atomicrmw_add", p, x, 4) }"#,
            r#"fn bad(p: &mut Int8, x: Int16) -> Int8 { @intrinsic("atomicrmw_add", p, x, 4) }"#,
            r#"fn bad(p: &mut Bool, x: Bool) -> Bool { @intrinsic("atomicrmw_min", p, x, 4) }"#,
            r#"fn bad(p: &mut Float, x: Float) -> Float { @intrinsic("atomicrmw_nand", p, x, 4) }"#,
            r#"fn bad(p: &mut UInt128, x: UInt128) -> UInt128 { @intrinsic("atomicrmw_max", p, x, 4) }"#,
        ] {
            let err = compile(text)
                .err()
                .unwrap_or_else(|| panic!("accepted {text}"));
            assert!(err.contains("atomic RMW"), "{text}: {err}");
        }
    }
}
