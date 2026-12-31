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
