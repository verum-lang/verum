//! A builder cannot certify a reader by itself. Require both actual
//! append receipts and a path on which no descriptor can escape.
use super::*;
use verum_vbc::instruction::{MemSubOpcode, RegRange};
use verum_vbc::interpreter::OBJECT_HEADER_SIZE;

#[derive(Clone, Copy, Debug)]
enum Exit {
    Separate,
    Joined,
    Publish,
    ImplicitArgument,
    ByteReads,
    LateAlias,
}

fn fixture(verified: bool, mode: Exit) -> Interpreter {
    let mut module = VbcModule::new("reader".into());
    let mut f = FunctionDescriptor::new(module.intern_string("reader.collect"));
    f.id = FunctionId(0);
    f.register_count = 14;
    f.return_type = TypeRef::Concrete(TypeId::LIST);
    f.has_source_body = true;
    for name in ["left", "right"] {
        f.params.push(ParamDescriptor {
            name: module.intern_string(name),
            type_ref: TEXT,
            ..Default::default()
        });
    }
    let bytes = TypeRef::Concrete(TypeId::U8);
    let mut code = List::from(vec![
        I::NewList {
            dst: Reg(2),
            capacity_hint: 2,
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        text(TextSubOpcode::AsBytes, 4, 0),
        I::Mov {
            dst: Reg(5),
            src: Reg(4),
        },
        text(TextSubOpcode::AsBytes, 6, 1),
        I::Mov {
            dst: Reg(7),
            src: Reg(6),
        },
        I::CallG {
            dst: Reg(8),
            func_id: 1,
            type_args: vec![bytes.clone()],
            args: RegRange::new(Reg(5), 1),
        },
        I::CallG {
            dst: Reg(9),
            func_id: 1,
            type_args: vec![bytes.clone()],
            args: RegRange::new(Reg(7), 1),
        },
        I::CmpI {
            op: CompareOp::Eq,
            dst: Reg(10),
            a: Reg(8),
            b: Reg(9),
        },
        I::JmpIf {
            cond: Reg(10),
            offset: if matches!(mode, Exit::ByteReads | Exit::LateAlias) {
                4
            } else {
                3
            },
        },
        I::Ref {
            dst: Reg(11),
            src: Reg(7),
        },
        if matches!(mode, Exit::Joined) {
            I::Jmp { offset: 2 }
        } else {
            I::Ret { value: Reg(3) }
        },
        I::LoadI {
            dst: Reg(10),
            value: 0,
        },
        I::GetE {
            dst: Reg(11),
            arr: Reg(5),
            idx: Reg(10),
        },
        I::CloneTyped {
            dst: Reg(10),
            src: Reg(11),
            type_ref: bytes.clone(),
        },
    ]);
    if matches!(mode, Exit::ByteReads | Exit::LateAlias) {
        // Behind the Ref, this path is opaque to descriptor retirement.
        // Append must still check the last read on that cold path. Only
        // the length register differs between the two images.
        let after_ref = code
            .iter()
            .position(|op| matches!(op, I::Ref { .. }))
            .unwrap()
            + 1;
        let last = if matches!(mode, Exit::LateAlias) {
            3
        } else {
            9
        };
        code.insert(
            after_ref,
            I::MemExtended {
                sub_op: MemSubOpcode::BytesCmp as u8,
                operands: vec![11, 5, 8, 8, 7, 9, last],
            },
        );
        code.push(I::LoadI {
            dst: Reg(11),
            value: 0,
        });
        // Equal inputs yield offset zero. Find the first byte at that
        // offset and read the element through the resulting index.
        code.push(I::MemExtended {
            sub_op: MemSubOpcode::BytesCmp as u8,
            operands: vec![11, 5, 11, 8, 7, 11, 9],
        });
        code.push(I::MemExtended {
            sub_op: MemSubOpcode::BytesFindByte as u8,
            operands: vec![11, 5, 11, 8, 10],
        });
        code.push(I::GetE {
            dst: Reg(10),
            arr: Reg(5),
            idx: Reg(11),
        });
    }
    if matches!(mode, Exit::ImplicitArgument) {
        // An unbound call with zero declared arguments need not select
        // a normal frame and can never license hidden register reads.
        code.push(I::CallM {
            dst: Reg(11),
            receiver: Reg(0),
            method_id: module.intern_string("to_text").0,
            args: RegRange::new(Reg(7), 0),
        });
    }
    let publish = matches!(mode, Exit::Publish);
    code.push(I::RefLocal {
        dst: Reg(12),
        src: Reg(3),
    });
    code.push(I::SetCallWitness {
        type_args: vec![if publish { borrowed() } else { bytes }],
    });
    code.push(I::CallM {
        dst: Reg(13),
        receiver: Reg(12),
        method_id: module.intern_string("push").0,
        args: RegRange::new(Reg(if publish { 7 } else { 10 }), 1),
    });
    code.push(I::Ret { value: Reg(3) });
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut module.bytecode) as u32;
    module.add_function(f);
    let mut reader = FunctionDescriptor::new(module.intern_string("reader.count"));
    reader.id = FunctionId(1);
    reader.register_count = 2;
    reader.has_source_body = true;
    reader.params.push(ParamDescriptor {
        name: module.intern_string("input"),
        type_ref: borrowed(),
        ..Default::default()
    });
    reader.return_type = INT;
    reader.bytecode_offset = module.bytecode.len() as u32;
    encode_instructions_with_fixup(
        &[
            I::CbgrExtended {
                sub_op: CbgrSubOpcode::SliceLen as u8,
                operands: vec![1, 0],
            },
            I::Ret { value: Reg(1) },
        ],
        &mut module.bytecode,
    );
    reader.bytecode_length = module.bytecode.len() as u32 - reader.bytecode_offset;
    module.add_function(reader);
    module.header.function_table_count = 2;
    let mut vm = if verified {
        let mut image = InterpreterImage::decode(&serialize_module(&module).unwrap()).unwrap();
        image.prepare_dispatch();
        image.instantiate(InterpreterConfig::default()).unwrap()
    } else {
        Interpreter::try_new(module.into()).unwrap()
    };
    vm.run_global_ctors().unwrap();
    vm
}

fn field(vm: &Interpreter, owner: Value, index: usize) -> Value {
    let data = owner.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
    let object = vm.state.heap.get_object(data).unwrap();
    Value::from_bits(u64::from_ne_bytes(
        object.data_slice()[index * 8..index * 8 + 8]
            .try_into()
            .unwrap(),
    ))
}

#[test]
fn independent_early_returns_can_retire_both_lent_descriptors() {
    for mode in [
        Exit::Separate,
        Exit::Joined,
        Exit::Publish,
        Exit::ImplicitArgument,
        Exit::ByteReads,
        Exit::LateAlias,
    ] {
        for verified in [false, true] {
            let mut vm = fixture(verified, mode);
            for sample in ["aΩ", "longer text", "z"] {
                let a = arg(&mut vm, sample);
                let b = arg(&mut vm, sample);
                let before = vm.state.heap.stats().total_frees;
                let result = vm
                    .execute_function_with_args(FunctionId(0), &[a, b])
                    .unwrap();
                assert_eq!(field(&vm, result, 0).try_as_i64(), Some(1));
                let entry = field(&vm, field(&vm, result, 2), 0);
                if matches!(mode, Exit::Publish) {
                    assert!(vm.state.heap.contains(entry.as_ptr()));
                    assert_eq!(vm.state.read_text(entry).as_deref(), Some(sample));
                } else {
                    assert_eq!(entry.try_as_i64(), Some(i64::from(sample.as_bytes()[0])));
                }
                let released = verified && matches!(mode, Exit::Separate | Exit::ByteReads);
                assert_eq!(
                    vm.state.heap.stats().total_frees - before,
                    if released { 2 } else { 0 },
                    "{mode:?} {verified:?}"
                );
                if released {
                    assert!(vm.state.registers.get(14, Reg(0)).is_unit());
                    for i in 4..=7 {
                        assert!(vm.state.registers.get(0, Reg(i)).is_unit());
                    }
                }
            }
        }
    }
}

#[test]
fn an_opaque_branch_keeps_its_own_return_live() {
    let mut vm = fixture(true, Exit::Separate);
    let a = arg(&mut vm, "abc");
    let b = arg(&mut vm, "de");
    let before = vm.state.heap.stats().total_frees;
    let result = vm
        .execute_function_with_args(FunctionId(0), &[a, b])
        .unwrap();
    assert_eq!(field(&vm, result, 0).try_as_i64(), Some(0));
    assert_eq!(vm.state.heap.stats().total_frees, before);
    let saved = vm.state.registers.get(0, Reg(7));
    assert!(vm.state.heap.contains(saved.as_ptr()));
    assert_eq!(vm.state.read_text(saved).as_deref(), Some("de"));
}
