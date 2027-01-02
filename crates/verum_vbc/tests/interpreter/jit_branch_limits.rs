//! Layout failures must be caught before publication, on every host.
use super::{AArch64Assembler, JitCompileError, PatchKind, emit_aarch64};
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{Instruction as I, Reg, RegRange},
    jit::verify::{
        CalleeResolution, JitRejectReason, MAX_JIT_REGISTERS, MAX_JIT_VIEWS, ScalarSlotKind,
        VerifiedNativeCall, VerifiedScalarRegion, verify_scalar_region_with_callees,
    },
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{TypeId, TypeRef},
};
use verum_common::List;

#[test]
fn every_branch_encoding_rejects_both_signed_overflows() {
    for (kind, bits, shift, opcode) in [
        (PatchKind::B, 26, 0, 0x1400_0000),
        (PatchKind::Bl, 26, 0, 0x9400_0000),
        (PatchKind::BCond(9), 19, 5, 0x5400_0009),
        (PatchKind::Cbz(11), 19, 5, 0xB400_000B),
        (PatchKind::Cbnz(13), 19, 5, 0xB500_000D),
        (PatchKind::ChildFailed, 19, 5, 0x3500_0000),
    ] {
        let span = 1_usize << (bits - 1);
        for (src, dst, field) in [(span, 0, span), (0, span - 1, span - 1), (0, 0, 0)] {
            assert_eq!(
                AArch64Assembler::encode_branch(&kind, src, dst),
                Ok(opcode | ((field as u32) << shift))
            );
        }
        for (source_word, target_word) in
            [(span + 1, 0), (0, span), (0, usize::MAX), (usize::MAX, 0)]
        {
            assert_eq!(
                AArch64Assembler::encode_branch(&kind, source_word, target_word),
                Err(JitCompileError::BranchOutOfRange {
                    source_word,
                    target_word,
                    bits,
                })
            );
        }
        let mut asm = AArch64Assembler::new();
        asm.emit(0);
        assert!(asm.patch_branch(0, span, &kind).is_err());
        assert_eq!(asm.words[0], 0);
    }
}

#[test]
fn pc_offsets_do_not_truncate_at_four_gibibytes() {
    let last = (u32::MAX / 4) as usize;
    assert_eq!(AArch64Assembler::byte_offset(last), Ok(u32::MAX - 3));
    for words in [last + 1, usize::MAX] {
        assert_eq!(
            AArch64Assembler::byte_offset(words),
            Err(JitCompileError::CodeTooLarge { words })
        );
    }
}

const CALLER: FunctionId = FunctionId(0);
const CHILD: FunctionId = FunctionId(1);
const ARITY: u8 = 128;

fn image(calls: usize, child_regs: u16) -> VbcModule {
    call_image(calls, child_regs, false)
}

fn call_image(calls: usize, child_regs: u16, backedge: bool) -> VbcModule {
    let mut m = VbcModule::new("jit_branch_limits".into());
    for (id, name, regs) in [
        (CALLER, "caller", u16::from(ARITY) + 1),
        (CHILD, "child", child_regs),
    ] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = id;
        f.register_count = regs;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        for _ in 0..ARITY {
            f.params.push(ParamDescriptor {
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            });
        }
        let mut body = List::new();
        let value = if id == CALLER {
            let dst = Reg(u16::from(ARITY));
            for _ in 0..calls {
                body.push(I::Call {
                    dst,
                    func_id: CHILD.0,
                    args: RegRange::new(Reg(0), ARITY),
                });
            }
            dst
        } else {
            Reg(0)
        };
        if backedge {
            body.push(I::JmpCmp {
                op: crate::instruction::CompareOp::Lt,
                a: Reg(0),
                b: Reg(1),
                offset: -1,
            });
        }
        body.push(I::Ret { value });
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        m.add_function(f);
    }
    m.header.function_table_count = 2;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

// Mock addresses are used for static lowering only. The cache test below
// resolves the real child through its own immutable image.
fn nomination() -> VerifiedNativeCall {
    VerifiedNativeCall {
        entry_ptr: 0x1000,
        fast_entry_ptr: None,
        callee_func_id: CHILD,
        callee_is_bridged_tagged: false,
        callee_is_bridged_ref_owner: false,
        callee_reg_count: u16::from(ARITY),
        callee_return_kind: ScalarSlotKind::Int,
        callee_has_backedge: false,
        callee_max_segment_steps: 1,
        callee_view_params: [None; MAX_JIT_VIEWS],
        callee_view_count: 0,
    }
}

fn verify(m: &VbcModule, nc: VerifiedNativeCall) -> Result<VerifiedScalarRegion, JitRejectReason> {
    verify_scalar_region_with_callees(m, CALLER, &m.typed_facts, false, &mut |id| {
        assert_eq!(id, CHILD);
        CalleeResolution::Native(nc)
    })
}

// No synthetic target is executed. Check the second call so the recovery PC
// must identify the caller's actual Call rather than the start of either body.
#[test]
fn child_failure_releases_the_outgoing_frame_before_recovering_the_call() {
    use crate::jit::{X86CallingConv, x86_64};

    let mut layouts = List::new();
    for tracked in [false, true] {
        let nc = VerifiedNativeCall {
            callee_has_backedge: tracked,
            ..nomination()
        };
        let m = call_image(2, nc.callee_reg_count, tracked);
        let region = verify(&m, nc).unwrap();
        assert_eq!(region.has_backedge, tracked);
        let pc = region.instructions[1].pc;
        assert_ne!(pc, 0);
        layouts.push((region, pc, u32::from(ARITY) * 8, tracked));
    }
    // Lower the same two call sites as the native re-entry test, even
    // when neither x86 ABI can be executed on this host. The forwarder
    // only passes the pointer, while the driver owns a local fuel counter.
    let m = nested_image();
    for (caller, callee, index, tracked, steps) in [
        (FORWARD, LEAF, 1, false, 6),
        (DRIVER, FORWARD, 3, true, 10),
    ] {
        let slots = m.get_function(callee).unwrap().register_count;
        let region = verify_scalar_region_with_callees(&m, caller, &m.typed_facts, false, &mut |id| {
            assert_eq!(id, callee);
            CalleeResolution::Native(VerifiedNativeCall {
                callee_reg_count: slots,
                callee_has_backedge: true,
                callee_max_segment_steps: steps,
                ..nomination()
            })
        }).unwrap();
        assert_eq!(region.has_backedge, tracked);
        let pc = pcs(&m, caller)[index];
        assert_eq!(region.instructions[index].pc, pc);
        layouts.push((region, pc, (u32::from(slots) * 8 + 15) & !15, tracked));
    }
    for (region, pc, regs, tracked) in layouts {
        let arm = emit_aarch64(&region).unwrap();
        assert!(arm.deopt_pcs.contains(&pc));
        let words = List::from_iter(
            arm.code
                .as_slice()
                .chunks_exact(4)
                .map(|b| u32::from_le_bytes(b.try_into().unwrap())),
        );
        let words = words.as_slice();
        let mut pos = words.iter().rposition(|&w| w == 0xd63f_0180).unwrap() + 1; // blr x12
        if tracked {
            assert_eq!(words[pos], 0xf940_0297); // ldr x23,[x20]
            pos += 1;
        }
        let branch = words[pos];
        assert_eq!(branch & !0x00ff_ffe0, 0x3500_0000); // cbnz w0
        let mut cold = pos + ((branch >> 5) & 0x7ffff) as usize;
        let pop = 0x9100_03ff | ((regs + 16) << 10);
        assert_eq!(words[pos + 1], 0xf940_03ea | ((regs / 8) << 10)); // ldr x10,[sp,#regs]
        assert_eq!(words[pos + 2], pop);
        assert!(cold > pos + 2);
        assert_eq!(words[cold], pop);
        cold += 1;
        if tracked {
            assert_eq!(words[cold], 0xf900_0297); // str x23,[x20]
            cold += 1;
        }
        assert_eq!(
            &words[cold..cold + 3],
            &[0xd280_000a | (pc << 5), 0xb900_02ca, 0xd280_0060,]
        ); // mov x10,#pc; str w10,[x22]; mov x0,#3

        for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
            let native = x86_64::emit_region_for_abi(&region, false, abi);
            assert!(native.deopt_pcs.contains(&pc));
            let code = native.code.as_slice();
            let (home, fuel, deopt) = match abi {
                X86CallingConv::SysV => (0, 0xd0, 0xc0),
                X86CallingConv::Win64 => (48, 0xc0, 0xb0),
            };
            let call = [0xb8, 0, 0x10, 0, 0, 0xff, 0xd0]; // mov eax,0x1000; call rax
            let mut pos = code.windows(call.len()).rposition(|b| b == call).unwrap() + call.len();
            if tracked {
                assert_eq!(
                    &code[pos..pos + 7],
                    &[0x4c, 0x8b, 0x5d, fuel, 0x4d, 0x8b, 0x2b]
                );
                pos += 7;
            }
            assert_eq!(&code[pos..pos + 4], &[0x85, 0xc0, 0x0f, 0x85]); // test eax,eax; jne
            let rel = i32::from_le_bytes(code[pos + 4..pos + 8].try_into().unwrap());
            let mut cold = pos + 8 + usize::try_from(rel).unwrap();
            pos += 8;
            let out = regs + home;
            if out + 16 <= 127 {
                // disp8 and sign-extended imm8 for the small frames.
                assert_eq!(&code[pos..pos + 5], &[0x4c, 0x8b, 0x54, 0x24, out as u8]);
                assert!(cold >= pos + 9);
                for release in [pos + 5, cold] {
                    assert_eq!(&code[release..release + 4], &[0x48, 0x83, 0xc4, (out + 16) as u8]);
                }
                cold += 4;
            } else {
                assert_eq!(&code[pos..pos + 4], &[0x4c, 0x8b, 0x94, 0x24]); // mov r10,[rsp+disp32]
                assert_eq!(code[pos + 4..pos + 8], out.to_le_bytes());
                assert!(cold >= pos + 15);
                for release in [pos + 8, cold] {
                    assert_eq!(&code[release..release + 3], &[0x48, 0x81, 0xc4]);
                    assert_eq!(code[release + 3..release + 7], (out + 16).to_le_bytes());
                }
                cold += 7;
            }
            if tracked {
                assert_eq!(
                    &code[cold..cold + 7],
                    &[0x4c, 0x8b, 0x5d, fuel, 0x4d, 0x89, 0x2b]
                );
                cold += 7;
            }
            assert_eq!(
                &code[cold..cold + 6],
                &[0x4c, 0x8b, 0x5d, deopt, 0x41, 0xba]
            );
            assert_eq!(code[cold + 6..cold + 10], pc.to_le_bytes());
            assert_eq!(
                &code[cold + 10..cold + 18],
                &[0x45, 0x89, 0x13, 0xb8, 3, 0, 0, 0]
            );
        }
    }
}

const LEAF: FunctionId = FunctionId(0);
const FORWARD: FunctionId = FunctionId(1);
const DRIVER: FunctionId = FunctionId(2);

// The middle frame has no local backedge. It forwards the same fuel
// pointer and overwrites an argument only after a successful child call.
// Its odd number of slots also exercises rounding of the outgoing frame.
fn nested_image() -> VbcModule {
    use crate::instruction::{BinaryIntOp, CompareOp, UnaryIntOp};

    let mut m = VbcModule::new("child_returns".into());
    let mut add = |id, name: &str, regs, body: &[I]| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = id;
        f.register_count = regs;
        for param in ["n", "divisor"] {
            f.params.push(ParamDescriptor {
                name: m.intern_string(param),
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            });
        }
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(body, &mut m.bytecode) as u32;
        m.add_function(f);
    };
    let small = |r, value| I::LoadSmallI { dst: Reg(r), value };
    let inc = |r| I::UnaryI {
        op: UnaryIntOp::Inc,
        dst: Reg(r),
        src: Reg(r),
    };
    let call = |id: FunctionId, r| I::Call {
        dst: Reg(r),
        func_id: id.0,
        args: RegRange::new(Reg(0), 2),
    };
    add(
        LEAF,
        "leaf",
        4,
        &[
            small(2, 0),
            I::JmpCmp {
                op: CompareOp::Ge,
                a: Reg(2),
                b: Reg(0),
                offset: 3,
            },
            inc(2),
            I::Jmp { offset: -2 },
            I::BinaryI {
                op: BinaryIntOp::Div,
                dst: Reg(3),
                a: Reg(2),
                b: Reg(1),
            },
            I::Ret { value: Reg(3) },
        ],
    );
    add(
        FORWARD,
        "forward",
        5,
        &[
            small(2, 17),
            call(LEAF, 1),
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(3),
                a: Reg(2),
                b: Reg(1),
            },
            I::Ret { value: Reg(3) },
        ],
    );
    add(
        DRIVER,
        "driver",
        5,
        &[
            small(2, 2),
            small(3, 0),
            small(4, 37),
            call(FORWARD, 4),
            inc(3),
            I::JmpCmp {
                op: CompareOp::Lt,
                a: Reg(3),
                b: Reg(2),
                offset: -2,
            },
            I::Ret { value: Reg(4) },
        ],
    );
    m.header.function_table_count = 3;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

// Decode relative PCs from the actual VBC, independently of either emitter.
fn pcs(m: &VbcModule, id: FunctionId) -> List<u32> {
    let f = m.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    let wire = &m.bytecode[start..start + f.bytecode_length as usize];
    let mut cursor = 0;
    let mut pcs = List::new();
    while cursor < wire.len() {
        pcs.push(cursor as u32);
        crate::bytecode::decode_instruction(wire, &mut cursor).unwrap();
    }
    pcs
}

#[test]
fn nested_status_preserves_the_caller_across_failure_and_reentry() {
    use crate::{
        interpreter::InterpreterError,
        jit::{
            JitCache, NativeExit, execute_tier0_with_args, host_supports_native_jit,
            resume_typed_in_tier0,
        },
    };
    use std::sync::Arc;

    if !host_supports_native_jit() {
        return;
    }
    let m = Arc::new(nested_image());
    let driver_pc = pcs(&m, DRIVER)[3];
    let forward_pc = pcs(&m, FORWARD)[1];
    let div_pc = pcs(&m, LEAF)[4];
    assert_ne!(driver_pc, forward_pc);
    assert_ne!(driver_pc, div_pc);
    let mut cache = JitCache::new(&m, 3);
    let expected = execute_tier0_with_args(Arc::clone(&m), DRIVER, &[4, 2]).unwrap();
    assert_eq!(expected.try_as_i64(), Some(19));
    assert!(matches!(
        execute_tier0_with_args(Arc::clone(&m), DRIVER, &[4, 0]),
        Err(InterpreterError::DivisionByZero)
    ));

    let outer = cache.get_or_compile(&m, DRIVER).unwrap();
    assert_eq!(outer.nested_frames, 2);
    assert_eq!(outer.nested_registers, 9);
    assert_eq!(outer.slot_kinds_at_pc(driver_pc), &[ScalarSlotKind::Int; 5]);
    let ok = |fuel| NativeExit::Returned {
        value: 19,
        remaining_fuel: fuel,
    };
    assert_eq!(outer.execute(&[4, 2], 15).unwrap(), ok(6));
    // The caller's taken branch targets the same Call as a child failure.
    // At fuel 4 the first child has already returned and the parent stops.
    let NativeExit::FuelExhausted { vbc_pc, regs } = outer.execute(&[4, 2], 4).unwrap() else {
        panic!("expected caller backedge");
    };
    assert_eq!(vbc_pc, driver_pc);
    assert_eq!(regs.as_slice(), &[4, 2, 2, 1, 19]);
    for (divisor, fuel, remaining, iterations, previous) in [
        (0, 15, 11, 0, 37), // division guard after four child backedges
        (2, 2, 0, 0, 37),   // first child out of fuel
        (2, 6, 0, 1, 19),   // second child out of fuel
    ] {
        let NativeExit::DeoptToTier0 {
            vbc_pc,
            regs,
            remaining_fuel,
        } = outer.execute(&[4, divisor], fuel).unwrap()
        else {
            panic!("expected failed child at fuel {fuel}");
        };
        assert_eq!((vbc_pc, remaining_fuel), (driver_pc, remaining));
        assert_eq!(regs.as_slice(), &[4, divisor, 2, iterations, previous]);
        let resumed = resume_typed_in_tier0(
            Arc::clone(&m),
            DRIVER,
            vbc_pc,
            regs.as_slice(),
            outer.slot_kinds_at_pc(vbc_pc),
        );
        if divisor == 0 {
            assert!(matches!(resumed, Err(InterpreterError::DivisionByZero)));
        } else {
            assert_eq!(resumed.unwrap().bits(), expected.bits());
        }
        assert_eq!(outer.execute(&[4, 2], 9).unwrap(), ok(0));
    }

    let middle = cache.get_or_compile(&m, FORWARD).unwrap();
    assert!(
        middle.has_backedge(),
        "transitive fuel must reach the driver"
    );
    let NativeExit::DeoptToTier0 {
        vbc_pc,
        regs,
        remaining_fuel,
    } = middle.execute(&[4, 0], 15).unwrap()
    else {
        panic!("expected failed leaf");
    };
    assert_eq!((vbc_pc, remaining_fuel), (forward_pc, 11));
    assert_eq!(&regs.as_slice()[..3], &[4, 0, 17]);
    assert_eq!(middle.execute(&[4, 2], 15).unwrap(), ok(11));
}

#[test]
fn metered_reentry_keeps_calls_separate_and_retires_only_completed_steps() {
    use crate::jit::{JitCache, NativeExit, execute_native_entry, host_supports_native_jit};
    use std::sync::Arc;

    if !host_supports_native_jit() {
        return;
    }
    let m = Arc::new(nested_image());
    let mut cache = JitCache::new(&m, 3);
    assert_eq!(cache.get_or_compile(&m, DRIVER).unwrap().nested_frames, 2);
    cache.select_metering(true);
    assert!(cache.get_or_compile(&m, DRIVER).is_none());
    assert!(cache.get_or_compile(&m, FORWARD).is_none());
    let leaf = cache.get_or_compile(&m, LEAF).unwrap();
    let pc = pcs(&m, LEAF);
    let run = |divisor, fuel, expected| {
        let mut retired = 0;
        let exit = execute_native_entry(
            leaf.entry_ptr(),
            2,
            leaf.register_count(),
            &[4, divisor],
            &[],
            fuel,
            &mut retired,
        )
        .unwrap();
        assert_eq!(retired, expected);
        exit
    };
    // One initialization + four triples (test, increment, jump).
    let NativeExit::FuelExhausted { vbc_pc, regs } = run(2, 3, 13) else {
        panic!("expected leaf backedge");
    };
    assert_eq!((vbc_pc, regs[2]), (pc[1], 4));
    // The final test retires, but a failing Div stays at its own PC.
    let NativeExit::DivisionByZero { vbc_pc, regs } = run(0, 4, 14) else {
        panic!("expected division guard");
    };
    assert_eq!((vbc_pc, regs[2]), (pc[4], 4));
    assert_eq!(
        run(2, 4, 16),
        NativeExit::Returned {
            value: 2,
            remaining_fuel: 0
        }
    );
    cache.select_metering(false);
    let outer = cache.get_or_compile(&m, DRIVER).unwrap();
    assert_eq!(outer.nested_frames, 2);
    assert_eq!(
        outer.execute(&[4, 2], 9).unwrap(),
        NativeExit::Returned {
            value: 19,
            remaining_fuel: 0
        }
    );
}

#[test]
fn runtime_child_is_never_linkable_even_after_standalone_compilation() {
    use crate::{
        format::LIST_FILL_VERSION,
        instruction::MemSubOpcode,
        jit::{JitCache, host_supports_native_jit},
        types::{CbgrTier, Mutability},
    };
    use std::sync::Arc;

    let mut m = VbcModule::new("runtime_child".into());
    m.header.version_minor = LIST_FILL_VERSION;
    let mut f = FunctionDescriptor::new(m.intern_string("fill"));
    f.id = LEAF;
    f.register_count = 4;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.params.push(ParamDescriptor {
        type_ref: TypeRef::Reference {
            inner: Box::new(TypeRef::Instantiated {
                base: TypeId::LIST,
                args: [TypeRef::Concrete(TypeId::INT)].into(),
            }),
            mutability: Mutability::Mutable,
            tier: CbgrTier::Tier0,
        },
        is_mut: true,
        ..Default::default()
    });
    for _ in 0..2 {
        f.params.push(ParamDescriptor {
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    }
    let body = [
        I::MemExtended {
            sub_op: MemSubOpcode::ListFill.to_byte(),
            operands: [0, 1, 2].into(),
        },
        I::Len {
            dst: Reg(3),
            arr: Reg(0),
            type_hint: 1,
        },
        I::Ret { value: Reg(3) },
    ];
    f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let verified = crate::jit::verify::verify_scalar_region(&m, LEAF, &m.typed_facts).unwrap();
    assert!(verified.has_runtime_ops);
    assert!(verified.view_params[0].writable);
    if !host_supports_native_jit() {
        return;
    }
    let m = Arc::new(m);
    for warm in [false, true] {
        let mut cache = JitCache::new(&m, 1);
        cache.select_metering(false);
        if warm {
            assert!(cache.get_or_compile(&m, LEAF).unwrap().has_runtime_ops());
        }
        for depth in [1, 2] {
            assert!(matches!(
                cache.compile_callee(&m, LEAF, depth),
                CalleeResolution::Unavailable
            ));
            let entry = cache.get_or_compile(&m, LEAF).unwrap();
            assert!(entry.has_runtime_ops());
            assert!(!entry.can_link_read_only());
        }
    }
}

#[test]
fn precompiled_child_must_pass_both_whole_frame_and_osr_link_checks() {
    use crate::{
        instruction::{CompareOp, UnaryIntOp},
        jit::{JitCache, JitSlot, host_supports_native_jit},
    };
    use std::sync::Arc;

    if !host_supports_native_jit() {
        return;
    }
    // NewList keeps the whole frame in Tier 0. Every native backedge
    // requires the same child as FORWARD, so no call-free OSR is possible.
    let mut m = nested_image();
    let mut f = FunctionDescriptor::new(m.intern_string("osr_parent"));
    f.id = FunctionId(3);
    f.params = m.get_function(LEAF).unwrap().params.clone();
    f.register_count = 5;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let body = [
        I::NewList {
            dst: Reg(4),
            capacity_hint: 0,
        },
        I::LoadSmallI {
            dst: Reg(2),
            value: 0,
        },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: Reg(2),
            b: Reg(0),
            offset: 4,
        },
        I::Call {
            dst: Reg(3),
            func_id: LEAF.0,
            args: RegRange::new(Reg(0), 2),
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(2),
            src: Reg(2),
        },
        I::Jmp { offset: -3 },
        I::Ret { value: Reg(2) },
    ];
    f.bytecode_offset = m.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    let osr = m.add_function(f);
    m.header.function_table_count = 4;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let m = Arc::new(m);
    let header = pcs(&m, osr)[2];
    let mut cache = JitCache::new(&m, 4);
    for (metered, runtime) in [
        (false, false),
        (true, false),
        (false, true),
        (true, false),
        (false, false),
    ] {
        cache.select_metering(metered);
        assert!(cache.loop_groups.is_empty());
        assert!(
            cache
                .slots
                .iter()
                .all(|slot| matches!(slot, JitSlot::Unseen))
        );
        let child = cache.get_or_compile(&m, LEAF).unwrap();
        assert!(child.has_backedge());
        assert!(!child.has_runtime_ops());
        assert!(!child.has_deopt_ops());
        assert!(child.view_params().is_empty());
        if runtime {
            // Isolate the runtime bit: a real ListFill also has writable
            // views and deopt ops. No modified descriptor is ever entered.
            let JitSlot::Compiled(child) = &mut cache.slots[LEAF.0 as usize] else {
                panic!("missing cached leaf");
            };
            child.has_runtime_ops = true;
            assert!(matches!(
                cache.compile_callee(&m, LEAF, 1),
                CalleeResolution::Unavailable
            ));
        }
        let admitted = !metered && !runtime;
        for _ in 0..2 {
            let frames = cache
                .get_or_compile(&m, FORWARD)
                .map(|entry| entry.nested_frames);
            assert_eq!(frames, admitted.then_some(1));
            let frames = cache
                .get_or_compile(&m, DRIVER)
                .map(|entry| entry.nested_frames);
            assert_eq!(frames, admitted.then_some(2));
            assert!(cache.get_or_compile(&m, osr).is_none());
            let frames = cache
                .get_or_compile_osr_loop(&m, osr, header)
                .map(|entry| entry.nested_frames);
            assert_eq!(frames, admitted.then_some(1));
        }
    }
}

#[test]
fn external_callee_frame_must_fit_its_descriptor_and_abi() {
    let nc = nomination();
    let m = image(1, nc.callee_reg_count);
    let ok = verify(&m, nc).expect("bounded frame");
    assert!(emit_aarch64(&ok).is_ok());
    for invalid in [
        VerifiedNativeCall {
            callee_reg_count: nc.callee_reg_count - 1,
            ..nc
        },
        VerifiedNativeCall {
            callee_reg_count: nc.callee_reg_count + 1,
            ..nc
        },
        VerifiedNativeCall {
            callee_view_count: MAX_JIT_VIEWS as u8 + 1,
            ..nc
        },
        VerifiedNativeCall {
            fast_entry_ptr: Some(0x2000),
            ..nc
        },
    ] {
        assert!(matches!(
            verify(&m, invalid),
            Err(JitRejectReason::UnsupportedInstruction { .. })
        ));
    }
    let too_many = MAX_JIT_REGISTERS + 1;
    let oversized = image(1, too_many);
    assert!(matches!(
        verify(
            &oversized,
            VerifiedNativeCall {
                callee_reg_count: too_many,
                ..nc
            }
        ),
        Err(JitRejectReason::UnsupportedInstruction { .. })
    ));
}

#[test]
fn verified_calls_can_put_the_first_failure_stub_beyond_imm19() {
    // Each subsequent ordinary call loads and stores 128 independent
    // registers. Even the argument copies alone exceed 2^18 words.
    let nc = nomination();
    let m = image(1100, nc.callee_reg_count);
    let region = verify(&m, nc).expect("1101 VBC instructions fit the verifier limit");
    assert!(matches!(
        emit_aarch64(&region),
        Err(JitCompileError::BranchOutOfRange { bits: 19, source_word, target_word })
            if target_word >= source_word + (1 << 18)
    ));

    #[cfg(target_arch = "aarch64")]
    if crate::jit::host_supports_native_jit() {
        use crate::jit::JitCache;
        use std::sync::Arc;

        let m = Arc::new(m);
        let mut cache = JitCache::new(&m, 2);
        cache.select_metering(false);
        assert!(cache.get_or_compile(&m, CHILD).is_some());
        let bytes = cache.arena_code_bytes();
        assert!(cache.get_or_compile(&m, CALLER).is_none());
        assert!(cache.declined_body(&m, CALLER, false));
        assert_eq!(cache.arena_code_bytes(), bytes);
        assert!(cache.get_or_compile(&m, CHILD).is_some());
    }
}
