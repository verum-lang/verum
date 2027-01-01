//! Reader arguments consist of one immutable view. Only its r0 placeholder
//! is initialized between entries, including when a compound reader calls
//! another reader. An earlier frame cannot supply a missing definition.
use super::{JitRejectReason, verify_scalar_region};
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, Instruction as I, Reg, RegRange},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{CbgrTier, FieldDescriptor, Mutability, TypeDescriptor, TypeId, TypeKind, TypeRef},
};
use verum_common::List;

const FIRST: FunctionId = FunctionId(0);
const SECOND: FunctionId = FunctionId(1);
const ROW: TypeId = TypeId(TypeId::FIRST_USER);

fn readers(nested: bool, define: [bool; 2]) -> VbcModule {
    let mut m = VbcModule::new("reader_join".into());
    let mut td = TypeDescriptor {
        id: ROW,
        name: m.intern_string("Row"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    td.fields.push(FieldDescriptor {
        name: m.intern_string("n"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        declaration_type: Some(TypeRef::Concrete(TypeId::INT)),
        ..Default::default()
    });
    m.types.push(td);
    let read = I::GetF {
        dst: Reg(1),
        obj: Reg(0),
        field_idx: 0,
    };
    let head = [read.clone(), I::Ret { value: Reg(1) }];
    let tail = [
        if nested {
            I::Call {
                dst: Reg(1),
                func_id: FIRST.0,
                args: RegRange::new(Reg(0), 1),
            }
        } else {
            read
        },
        I::JmpIf {
            cond: Reg(1),
            offset: 3,
        },
        if define[0] {
            I::LoadI {
                dst: Reg(4),
                value: 17,
            }
        } else {
            I::Nop
        },
        I::Jmp { offset: 2 },
        if define[1] {
            I::LoadI {
                dst: Reg(4),
                value: -11,
            }
        } else {
            I::Nop
        },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(4),
            a: Reg(4),
            b: Reg(1),
        },
        I::Ret { value: Reg(4) },
    ];
    for (id, name, body) in [
        (FIRST, "head", head.as_slice()),
        (SECOND, "tail", tail.as_slice()),
    ] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = id;
        f.register_count = 5;
        f.params.push(ParamDescriptor {
            name: m.intern_string("row"),
            type_ref: TypeRef::Concrete(ROW),
            ..Default::default()
        });
        f.semantic_params = Some(List::from_iter([Some(TypeRef::reference(
            TypeRef::Concrete(ROW),
            Mutability::Immutable,
            CbgrTier::Tier0,
        ))]));
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(body, &mut m.bytecode) as u32;
        assert_eq!(m.add_function(f), id);
    }
    m.finalize_header();
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

#[test]
fn a_missing_definition_on_either_arm_rejects_the_reader() {
    for defs in [[true, true], [true, false], [false, true]] {
        let m = readers(false, defs);
        let result = verify_scalar_region(&m, SECOND, &m.typed_facts);
        if defs == [true, true] {
            result.unwrap();
        } else {
            assert!(
                matches!(result, Err(JitRejectReason::UnsupportedInstruction { detail, .. })
                if detail.contains("mixed or uninitialized register read on r4"))
            );
        }
    }
}

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[test]
fn poisoned_scratch_cannot_change_a_branch_or_a_nested_reader() {
    use crate::{
        Value,
        jit::{
            JitArrayView, JitCache, NativeViews, STATUS_NORMAL_RETURN,
            borrowed_run::{Reader, ReaderWindow},
            host_supports_native_jit, run_native_window,
        },
    };
    use std::sync::Arc;
    if !host_supports_native_jit() {
        return;
    }
    for nested in [false, true] {
        let module = Arc::new(readers(nested, [true, true]));
        let mut cache = JitCache::new(&module, 2);
        let entries = [FIRST, SECOND].map(|id| {
            let entry = cache.get_or_compile(&module, id).unwrap();
            assert!(entry.can_link_read_only());
            assert_eq!(entry.register_count(), 5);
            assert_eq!(entry.view_params().len(), 1);
            Reader {
                entry_ptr: entry.entry_ptr(),
                view_start: 0,
            }
        });
        let layout = ReaderWindow::new(5).unwrap();
        #[cfg(target_arch = "aarch64")]
        let code = crate::jit::aarch64::emit_borrowed_group(&entries, layout).unwrap();
        #[cfg(target_arch = "x86_64")]
        let code = crate::jit::x86_64::emit_borrowed_group(&entries, layout);
        assert!(!code.is_empty());
        let group = cache.arena.allocate(code.as_slice()).unwrap().as_ptr() as usize;
        for (n, expected) in [(0, 17), (1, -10), (125, 114), (-5, -16)] {
            let mut word = Value::from_i64(n).to_bits();
            let views = [JitArrayView {
                data: &mut word,
                len: 1,
            }];
            let run = |entry, regs: &mut [i64]| {
                let exit =
                    run_native_window(entry, regs, NativeViews::Fixed(&views), 7, &mut 0).unwrap();
                assert_eq!(exit.status, STATUS_NORMAL_RETURN);
                assert_eq!(exit.consumed(7), 0);
                exit.value
            };
            for poison in [i64::MIN, i64::MAX, -1, 0x5555_5555_5555_5555] {
                let mut words = [poison; 7];
                words[0] = 0;
                assert_eq!(run(entries[0].entry_ptr, &mut words[..5]), n);
                assert_eq!(words[4], poison);
                words[0] = 0;
                assert_eq!(run(entries[1].entry_ptr, &mut words[..5]), expected);
                words.fill(poison);
                run(group, &mut words);
                assert_eq!(words[5..], [n, expected]);
                assert_eq!(word, Value::from_i64(n).to_bits());
            }
        }
    }
}
