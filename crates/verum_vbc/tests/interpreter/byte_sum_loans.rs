//! The observable result is still a real sum. The private descriptors
//! can be retired only after every helper has discharged its loans.
use super::*;
use verum_vbc::{instruction::RegRange, interpreter::OBJECT_HEADER_SIZE};

fn word(vm: &Interpreter, sum: Value, offset: usize) -> Value {
    let object = vm
        .state
        .heap
        .get_object(sum.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
        .unwrap();
    Value::from_bits(u64::from_ne_bytes(
        object.data_slice()[offset..offset + 8].try_into().unwrap(),
    ))
}

fn make(dst: u16, arity: u32) -> I {
    I::MakeVariantTyped {
        dst: Reg(dst),
        type_id: TypeId::MAYBE.0,
        tag: arity,
        field_count: arity,
    }
}

#[test]
fn a_fresh_result_can_carry_a_comparison_but_never_a_view() {
    for payload in [None, Some(9), Some(4)] {
        let mut code = byte_span_loans::spans(false, false);
        code.pop();
        code.push(make(8, u32::from(payload.is_some())));
        if let Some(src) = payload {
            code.push(I::SetVariantData {
                variant: Reg(8),
                field: 0,
                value: Reg(src),
            });
        }
        code.push(I::Ret { value: Reg(8) });
        for verified in [false, true] {
            let mut vm = machine(&code, TypeRef::Concrete(TypeId::MAYBE), verified);
            let args = [arg(&mut vm, "xy"), arg(&mut vm, "xy")];
            let before = vm.state.heap.stats().clone();
            let out = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 3);
            assert_eq!(after.elided_allocs, before.elided_allocs);
            assert_eq!(
                after.total_frees - before.total_frees,
                if verified && payload != Some(4) { 2 } else { 0 }
            );
            match payload {
                None => assert_eq!(word(&vm, out, 0).to_bits(), 0),
                Some(9) => assert_eq!(word(&vm, out, 8).try_as_i64(), Some(0)),
                _ => assert_eq!(vm.state.read_text(word(&vm, out, 8)).as_deref(), Some("xy")),
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Mode {
    Read,
    AppendView,
    ReturnView,
    WrongReceiver,
}

#[test]
fn a_cleanup_cannot_observe_a_later_byte_copy_even_on_the_cold_edge() {
    for source in [5, 4] {
        let code = [
            text(TextSubOpcode::AsBytes, 3, 0),
            I::LoadI {
                dst: Reg(5),
                value: 0,
            },
            I::TryBegin { handler_offset: 5 },
            I::Mov {
                dst: Reg(4),
                src: Reg(3),
            },
            I::TryEnd,
            make(6, 0),
            I::Ret { value: Reg(6) },
            I::DropTyped {
                src: Reg(source),
                type_ref: INT,
            },
            I::RethrowException,
        ];
        let mut vm = machine(&code, TypeRef::Concrete(TypeId::MAYBE), true);
        let args = [arg(&mut vm, "ok"), arg(&mut vm, "")];
        let before = vm.state.heap.stats().total_frees;
        let out = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
        assert_eq!(word(&vm, out, 0).to_bits(), 0);
        assert_eq!(
            vm.state.heap.stats().total_frees - before,
            u64::from(source == 5)
        );
    }
}

fn table_reader(mode: Mode, verified: bool) -> Interpreter {
    let table = TypeRef::Instantiated {
        base: TypeId::LIST,
        args: vec![INT],
    };
    let mut m = VbcModule::new("loans".into());
    let method_id = m.intern_string("push").0;
    let mut add = |name: &str, params: &[TypeRef], ret: TypeRef, code: &[I]| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.register_count = 12;
        f.has_source_body = true;
        f.return_type = ret.clone();
        f.semantic_return = Some(ret);
        for (i, ty) in params.iter().enumerate() {
            f.params.push(ParamDescriptor {
                name: m.intern_string(["first", "second", "values"][i]),
                type_ref: ty.clone(),
                ..Default::default()
            });
        }
        f.semantic_params = Some(params.iter().cloned().map(Some).collect());
        f.bytecode_offset = m.bytecode.len() as u32;
        encode_instructions_with_fixup(code, &mut m.bytecode);
        f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
        m.add_function(f);
    };
    add(
        "loans.owner",
        &[TEXT, TEXT],
        TypeRef::Concrete(TypeId::MAYBE),
        &[
            text(TextSubOpcode::AsBytes, 2, 0),
            text(TextSubOpcode::AsBytes, 3, 1),
            I::CallG {
                dst: Reg(4),
                func_id: 3,
                type_args: vec![TypeRef::Concrete(TypeId::U8)],
                args: RegRange::new(Reg(3), 1),
            },
            I::LoadI {
                dst: Reg(5),
                value: 0,
            },
            I::CmpI {
                op: CompareOp::Eq,
                dst: Reg(6),
                a: Reg(4),
                b: Reg(5),
            },
            I::JmpNot {
                cond: Reg(6),
                offset: 3,
            },
            make(11, 0),
            I::Ret { value: Reg(11) },
            I::Call {
                dst: Reg(7),
                func_id: 1,
                args: RegRange::new(Reg(3), 1),
            },
            I::Mov {
                dst: Reg(8),
                src: Reg(2),
            },
            I::Mov {
                dst: Reg(9),
                src: Reg(3),
            },
            I::Ref {
                dst: Reg(10),
                src: Reg(7),
            },
            I::Call {
                dst: Reg(6),
                func_id: 2,
                args: RegRange::new(Reg(8), 3),
            },
            make(11, 1),
            I::SetVariantData {
                variant: Reg(11),
                field: 0,
                value: Reg(6),
            },
            I::Ret { value: Reg(11) },
        ],
    );
    add(
        "loans.collect",
        &[borrowed()],
        table.clone(),
        &[
            I::CallG {
                dst: Reg(1),
                func_id: 3,
                type_args: vec![TypeRef::Concrete(TypeId::U8)],
                args: RegRange::new(Reg(0), 1),
            },
            I::NewList {
                dst: Reg(2),
                capacity_hint: 2,
            },
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
            I::RefLocal {
                dst: Reg(4),
                src: Reg(if matches!(mode, Mode::WrongReceiver) {
                    0
                } else {
                    3
                }),
            },
            I::SetCallWitness {
                type_args: vec![INT],
            },
            I::CallM {
                dst: Reg(5),
                receiver: Reg(4),
                method_id,
                args: RegRange::new(
                    Reg(if matches!(mode, Mode::AppendView) {
                        0
                    } else {
                        1
                    }),
                    1,
                ),
            },
            I::Ret { value: Reg(3) },
        ],
    );
    add(
        "loans.read",
        &[borrowed(), borrowed(), table],
        INT,
        &[
            I::LoadI {
                dst: Reg(3),
                value: 0,
            },
            I::GetE {
                dst: Reg(4),
                arr: Reg(0),
                idx: Reg(3),
            },
            I::GetE {
                dst: Reg(5),
                arr: Reg(1),
                idx: Reg(3),
            },
            I::GetE {
                dst: Reg(6),
                arr: Reg(2),
                idx: Reg(3),
            },
            I::CloneTyped {
                dst: Reg(7),
                src: Reg(6),
                type_ref: INT,
            },
            I::Ret {
                value: Reg(if matches!(mode, Mode::ReturnView) {
                    1
                } else {
                    7
                }),
            },
        ],
    );
    add("loans.width", &[borrowed()], INT, &length_reader());
    m.header.function_table_count = m.functions.len() as u32;
    let mut vm = if verified {
        let mut image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        image.prepare_dispatch();
        image.instantiate(InterpreterConfig::default()).unwrap()
    } else {
        Interpreter::try_new(m.into()).unwrap()
    };
    vm.run_global_ctors().unwrap();
    vm
}

#[test]
fn closed_table_reader_checks_cold_and_cached_edges_and_keeps_its_result() {
    let mut before = table_reader(Mode::Read, false);
    let mut checked = table_reader(Mode::Read, true);
    for needle in ["aaa", "", "λβγν", "x"] {
        let mut baseline = None;
        for (vm, proved) in [(&mut before, false), (&mut checked, true)] {
            let args = [arg(vm, "a longer subject"), arg(vm, needle)];
            let old = vm.state.heap.stats().clone();
            let start = vm.state.global_instruction_count;
            let out = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
            let stats = vm.state.heap.stats();
            let actual = (
                vm.state.global_instruction_count - start,
                stats.total_allocs - old.total_allocs,
                stats.total_bytes - old.total_bytes,
            );
            assert_eq!(*baseline.get_or_insert(actual), actual);
            assert_eq!(
                stats.total_frees - old.total_frees,
                if proved { 2 } else { 0 }
            );
            if needle.is_empty() {
                assert_eq!(word(vm, out, 0).to_bits(), 0);
            } else {
                assert_eq!(word(vm, out, 8).try_as_i64(), Some(needle.len() as i64));
            }
            assert_eq!(
                vm.state.read_text(args[0]).as_deref(),
                Some("a longer subject")
            );
        }
    }
}

#[test]
fn an_opaque_helper_on_a_cold_arm_cannot_certify_an_early_exit() {
    for mode in [Mode::ReturnView, Mode::AppendView, Mode::WrongReceiver] {
        let mut vm = table_reader(mode, true);
        let args = [arg(&mut vm, "ok"), arg(&mut vm, "")];
        let before = vm.state.heap.stats().total_frees;
        let out = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
        assert_eq!(word(&vm, out, 0).to_bits(), 0);
        assert_eq!(vm.state.heap.stats().total_frees, before, "{mode:?}");
    }
}
