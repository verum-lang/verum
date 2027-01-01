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

/// The scalar edge retires a temporary, then a wider reader receives
/// the same loan. Each fresh invocation must bind the current owner and
/// generation, even if the previous invocation stopped at the second Ref.
#[test]
fn reader_inputs_survive_an_unrelated_drop_only_until_dispatch() {
    use crate::{
        Value,
        instruction::{CompareOp, UnaryIntOp},
        interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
        jit::{JitPolicy, NATIVE_FUEL, borrowed_run::execute, host_supports_native_jit},
    };
    if !host_supports_native_jit() {
        return;
    }
    let mut module = readers(false, [true, true]);
    const DIVIDE: FunctionId = FunctionId(2);
    const ROOT: FunctionId = FunctionId(3);
    let mut divide = module.get_function(FIRST).unwrap().clone();
    divide.id = DIVIDE;
    divide.name = module.intern_string("divide");
    divide.register_count = 32;
    divide.bytecode_offset = module.bytecode.len() as u32;
    divide.bytecode_length = encode_instructions_with_fixup(&[
        I::GetF { dst: Reg(1), obj: Reg(0), field_idx: 0 },
        I::UnaryI { op: UnaryIntOp::Dec, dst: Reg(1), src: Reg(1) },
        I::LoadI { dst: Reg(2), value: 12 },
        I::BinaryI { op: BinaryIntOp::Div, dst: Reg(31), a: Reg(2), b: Reg(1) },
        I::Ret { value: Reg(31) },
    ], &mut module.bytecode) as u32;
    assert_eq!(module.add_function(divide), DIVIDE);
    let code = [
        I::Nop,
        I::Ref { dst: Reg(1), src: Reg(0) },
        I::Mov { dst: Reg(2), src: Reg(1) },
        I::Call { dst: Reg(1), func_id: FIRST.0, args: RegRange::new(Reg(2), 1) },
        I::Mov { dst: Reg(4), src: Reg(1) },
        I::LoadI { dst: Reg(6), value: 0 },
        I::CmpI { op: CompareOp::Ne, dst: Reg(7), a: Reg(4), b: Reg(6) },
        I::DropTyped { src: Reg(6), type_ref: TypeRef::Concrete(TypeId::INT) },
        I::JmpIf { cond: Reg(7), offset: 2 },
        I::Ret { value: Reg(4) },
        I::Ref { dst: Reg(1), src: Reg(0) },
        I::Mov { dst: Reg(3), src: Reg(1) },
        I::Call { dst: Reg(1), func_id: DIVIDE.0, args: RegRange::new(Reg(3), 1) },
        I::Mov { dst: Reg(5), src: Reg(1) },
        I::Ret { value: Reg(5) },
    ];
    let mut root = module.get_function(FIRST).unwrap().clone();
    root.id = ROOT;
    root.name = module.intern_string("caller");
    root.semantic_params = None;
    root.register_count = 8;
    let start = module.bytecode.len();
    root.bytecode_offset = start as u32;
    root.bytecode_length = encode_instructions_with_fixup(&code, &mut module.bytecode) as u32;
    let mut cursor = 0;
    let pcs = code.map(|_| {
        let pc = cursor as u32;
        crate::bytecode::decode_instruction(&module.bytecode[start..], &mut cursor).unwrap();
        pc
    });
    assert_eq!(module.add_function(root), ROOT);
    module.finalize_header();
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let bytes = crate::serialize::serialize_interpreter_cache(&mut module).unwrap();
    let make = |jit_policy| {
        let mut image = InterpreterImage::decode_cache(&bytes).unwrap();
        image.prepare_dispatch();
        image.instantiate(InterpreterConfig {
            jit_policy, max_instructions: 0, timeout_ms: 0, count_instructions: false,
            cancel_flag: None, ..Default::default()
        }).unwrap()
    };
    let row = |vm: &mut Interpreter, n| {
        let bits = Value::from_i64(n).to_bits().to_ne_bytes();
        let obj = vm.state.heap.alloc_with_init(ROW, bits.len(), |data| data.copy_from_slice(&bits)).unwrap();
        Value::from_ptr(obj.as_ptr())
    };
    let [mut ordinary, mut native] = [JitPolicy::Disabled, JitPolicy::AllowNative].map(make);
    for n in [3, 4, 5, 0, 7] {
        for vm in [&mut ordinary, &mut native] {
            let owner = row(vm, n);
            let before = vm.state.stats.cbgr_stats.tier0_refs;
            let out = vm.execute_function_with_args(ROOT, &[owner]).unwrap();
            assert_eq!(out.try_as_i64(), Some(if n == 0 { 0 } else { 12 / (n - 1) }));
            assert_eq!(vm.state.stats.cbgr_stats.tier0_refs - before, if n == 0 { 1 } else { 2 });
        }
    }
    let base = native.state.call_stack.push_frame(ROOT, 8, 0, Reg(0)).unwrap();
    native.state.registers.push_frame(8);
    native.state.call_stack.current_mut().unwrap().parameter_convention_checked = true;
    let exact = u64::MAX - NATIVE_FUEL;
    // Three outstanding steps in the first reader, four on the edge and
    // four in the tail. The second Ref is unpaid on a refused tail.
    for (n, count, limit, stop, steps, loans) in [
        (3, 8, 0, 14, 11, 2),
        (3, 8, 9, 1, 0, 0),
        (0, 8, 0, 5, 3, 1),
        (1, 8, 0, 10, 7, 1),
        (4, exact - 11, 0, 10, 7, 1),
        (5, exact - 12, 0, 14, 11, 2),
    ] {
        let input = row(&mut native, n);
        let s = &mut native.state;
        s.registers.bump_generation(base);
        let generation = s.registers.get_generation(base);
        let temp = s.registers.get_generation(base + 6);
        s.set_reg(Reg(0), input);
        for i in 1..8 {
            s.set_reg(Reg(i), Value::unit());
        }
        s.set_pc(pcs[1]);
        s.global_instruction_count = count;
        s.config.max_instructions = limit;
        let before = s.stats.cbgr_stats.tier0_refs;
        assert_eq!(s.in_test_dispatch(|s| execute(s, ROOT, pcs[1]).unwrap()), loans > 0);
        assert_eq!(s.pc(), pcs[stop]);
        assert_eq!(s.global_instruction_count, count + steps);
        assert_eq!(s.stats.cbgr_stats.tier0_refs - before, loans);
        assert_eq!(s.get_reg(Reg(0)).bits(), input.bits());
        assert_eq!(s.registers.get_generation(base), generation);
        assert_eq!(s.registers.get_generation(base + 6) != temp, stop >= 10);
        assert_eq!(s.get_reg(Reg(4)).try_as_i64(), (loans > 0).then_some(n));
        assert_eq!(s.get_reg(Reg(5)).try_as_i64(), (loans == 2).then(|| 12 / (n - 1)));
        for (i, r) in [Reg(2), Reg(3)].into_iter().enumerate() {
            let actual = s.get_reg(r);
            if (i as u64) < loans {
                assert!(actual.is_cbgr_regref() && !actual.cbgr_regref_is_mut());
                assert_eq!(actual.cbgr_regref_abs(), base);
                assert_eq!(actual.cbgr_regref_generation(), generation);
            } else {
                assert!(actual.is_unit());
            }
        }
    }
    native.state.call_stack.pop_frame().unwrap();
    native.state.registers.pop_frame(base);
    native.state.global_instruction_count = 0;
    for vm in [&mut ordinary, &mut native] {
        let input = row(vm, 1);
        assert!(matches!(
            vm.execute_function_with_args(ROOT, &[input]), Err(InterpreterError::DivisionByZero)
        ));
    }
    assert_eq!(native.state.call_stack.stack_trace(), ordinary.state.call_stack.stack_trace());
}
