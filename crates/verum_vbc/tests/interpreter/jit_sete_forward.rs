//! A successful typed store proves one read on its fallthrough edge.
//! Check the emitted guard PCs for all ABIs and the live image on this host.
use crate::{
    Value,
    bytecode::encode_instructions_with_fixup,
    instruction::{CompareOp, Instruction as I, Reg, UnaryFloatOp, UnaryIntOp},
    interpreter::{InterpreterConfig, InterpreterImage},
    jit::{
        JitPolicy, X86CallingConv, host_supports_native_jit, verify::verify_scalar_region,
        x86_64::emit_region_for_abi,
    },
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{CbgrTier, Mutability, TypeId, TypeRef},
};
use verum_common::List;

const F: FunctionId = FunctionId(0);
const XS: Reg = Reg(0);
const INDEX: Reg = Reg(1);
const ARG: Reg = Reg(2);
const VAL: Reg = Reg(3);
const RESULT: Reg = Reg(4);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Case {
    Same,
    Next,
    Bypass,
    Clobber,
    Replace,
    Literal,
}

fn image(ty: TypeId, case: Case) -> VbcModule {
    let mut m = VbcModule::new("store_forward".into());
    let mut f = FunctionDescriptor::new(m.intern_string("put_and_read"));
    f.id = F;
    f.register_count = 5;
    f.return_type = TypeRef::Concrete(ty);
    let list = TypeRef::Reference {
        inner: Box::new(TypeRef::Instantiated {
            base: TypeId::LIST,
            args: [TypeRef::Concrete(ty)].into(),
        }),
        mutability: Mutability::Mutable,
        tier: CbgrTier::Tier0,
    };
    for (name, type_ref) in [
        ("xs", list),
        ("idx", TypeRef::Concrete(TypeId::INT)),
        ("value", TypeRef::Concrete(ty)),
    ] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref,
            ..Default::default()
        });
    }
    let neg = |src| match ty {
        TypeId::FLOAT => I::UnaryF {
            op: UnaryFloatOp::Neg,
            src,
            dst: VAL,
        },
        _ => I::UnaryI {
            op: UnaryIntOp::Neg,
            src,
            dst: VAL,
        },
    };
    let mut body = List::new();
    if case == Case::Literal {
        body.push(if ty == TypeId::INT {
            I::LoadI {
                dst: VAL,
                value: -7,
            }
        } else {
            I::LoadF {
                dst: VAL,
                value: -0.0,
            }
        });
    } else {
        body.push(neg(ARG));
    }
    if case == Case::Bypass {
        body.push(I::JmpCmp {
            op: CompareOp::Eq,
            a: INDEX,
            b: INDEX,
            offset: 2,
        });
    }
    body.push(I::SetE {
        arr: XS,
        idx: INDEX,
        value: VAL,
    });
    if case == Case::Next {
        body.push(I::UnaryI {
            op: UnaryIntOp::Inc,
            src: INDEX,
            dst: INDEX,
        });
    } else if case == Case::Clobber {
        body.push(neg(VAL));
    } else if case == Case::Replace {
        body.push(I::SetE {
            arr: XS,
            idx: INDEX,
            value: ARG,
        });
    }
    body.push(I::GetE {
        arr: XS,
        idx: INDEX,
        dst: RESULT,
    });
    body.push(I::Ret { value: RESULT });
    f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

#[test]
fn typed_store_proves_only_the_same_element_on_a_dominated_edge() {
    for ty in [TypeId::FLOAT, TypeId::INT] {
        for case in [Case::Same, Case::Next, Case::Bypass] {
            let m = image(ty, case);
            let r = verify_scalar_region(&m, F, &m.typed_facts).unwrap();
            let store = r
                .instructions
                .iter()
                .find(|i| matches!(i.instr, I::SetE { .. }))
                .unwrap()
                .pc;
            let read = r
                .instructions
                .iter()
                .find(|i| matches!(i.instr, I::GetE { .. }))
                .unwrap()
                .pc;
            for metered in [false, true] {
                for code in [
                    super::emit_region(&r, metered).unwrap(),
                    emit_region_for_abi(&r, metered, X86CallingConv::SysV),
                    emit_region_for_abi(&r, metered, X86CallingConv::Win64),
                ] {
                    assert!(code.pc_map.iter().any(|p| p.vbc_pc == read));
                    assert!(code.deopt_pcs.contains(&store));
                    assert_eq!(
                        code.deopt_pcs.contains(&read),
                        case != Case::Same,
                        "{case:?} {ty:?} {metered}"
                    );
                }
            }
        }
    }
}

#[test]
fn typed_store_and_tier_zero_agree_on_reentry_guards_and_index_changes() {
    if !host_supports_native_jit() {
        return;
    }
    for ty in [TypeId::INT, TypeId::FLOAT] {
        for case in [
            Case::Same,
            Case::Next,
            Case::Bypass,
            Case::Clobber,
            Case::Replace,
            Case::Literal,
        ] {
            let val = |n: i64| {
                if ty == TypeId::INT {
                    Value::from_i64(n)
                } else {
                    Value::from_f64(n as f64)
                }
            };
            // Compare integers by value because deopt may box the result.
            let bits = |v: Value| {
                if ty == TypeId::INT {
                    v.as_i64() as u64
                } else {
                    v.to_bits()
                }
            };
            let machine = |jit_policy| {
                InterpreterImage::from_linked(image(ty, case).into())
                    .unwrap()
                    .instantiate(InterpreterConfig {
                        jit_policy,
                        max_instructions: 1000,
                        timeout_ms: 0,
                        count_instructions: false,
                        ..Default::default()
                    })
                    .unwrap()
            };
            let mut native = machine(JitPolicy::AllowNative);
            let mut tier0 = machine(JitPolicy::Disabled);
            // Next fails at the read after a committed store. The other
            // failing stores must leave both original words intact.
            let oob = if case == Case::Next { 1 } else { 2 };
            for (ix, n) in [(0, 0), (0, 7), (0, -(1 << 47)), (oob, 12)] {
                let mut results = List::new();
                for vm in [&mut tier0, &mut native] {
                    let xs = vm.alloc_list(&[val(11), val(19)]).unwrap();
                    let start = vm.state.global_instruction_count;
                    let res = vm.execute_function_with_args(F, &[xs, Value::from_i64(ix), val(n)]);
                    let row = vm.state.list_elements(xs).unwrap();
                    assert_eq!(row.len(), 2);
                    if ix == oob {
                        assert!(
                            matches!(
                                res,
                                Err(crate::interpreter::InterpreterError::IndexOutOfBounds {
                                    index: 2,
                                    length: 2
                                })
                            ),
                            "{case:?} {res:?}"
                        );
                        assert_eq!(bits(row[0]), bits(val(11)));
                        assert_eq!(
                            bits(row[1]),
                            bits(val(if case == Case::Next { -12 } else { 19 }))
                        );
                    } else {
                        assert!(res.is_ok(), "{case:?} {res:?}");
                    }
                    results.push((
                        res.ok().map(bits),
                        bits(row[0]),
                        bits(row[1]),
                        vm.state.global_instruction_count - start,
                    ));
                }
                assert_eq!(results[0], results[1], "{case:?} {ty:?} i={ix} n={n}");
            }
            let exits = native.state.baseline_jit().unwrap().live_frame_exits();
            assert!(
                exits.returned > 0 && exits.deoptimized > 0,
                "{case:?} {ty:?} {exits:?}"
            );
        }
    }
}
