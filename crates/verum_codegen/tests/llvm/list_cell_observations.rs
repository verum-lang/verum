//! An incoming word can be the address of a List slot. Only the selected
//! container observations may unwrap it. Keep the calls and anchors real.
use super::{FunctionId, I, List, Reg, VbcModule};
use crate::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    bytecode::encode_instructions_with_fixup, codegen::VbcCodegen, instruction::RegRange,
};

fn install(module: &mut VbcModule, id: FunctionId, body: List<I>) {
    let start = module.bytecode.len() as u32;
    let length = encode_instructions_with_fixup(&body, &mut module.bytecode);
    let desc = module.get_function_mut(id).unwrap();
    desc.bytecode_offset = start;
    desc.bytecode_length = length as u32;
    desc.register_count = desc.register_count.max(8);
    desc.instructions = Some(body.into());
}

#[derive(Debug, Clone, Copy)]
enum Input {
    Slot,
    Reassigned,
    ConflictingCall,
    Object,
}

#[test]
fn list_observations_require_an_unchanged_argument_and_unanimous_calls() {
    let ast = Parser::new(
        "fn touch(items: &mut List<Int>) -> Int { 0 }
         fn main() -> Int { 0 }",
    )
    .parse_module()
    .unwrap();
    // An opaque operation forces the callee to justify each load locally.
    // With a complete scalar summary, each caller that passes a slot can
    // instead load once, before entering touch. Object arguments never load.
    for (input, opaque, loads, caller_loads) in [
        (Input::Slot, true, 4, 0),
        (Input::Reassigned, true, 1, 0),
        (Input::ConflictingCall, true, 0, 0),
        (Input::Object, true, 0, 0),
        (Input::Slot, false, 0, 1),
        (Input::Reassigned, false, 0, 1),
        (Input::ConflictingCall, false, 0, 1),
        (Input::Object, false, 0, 0),
    ] {
        let mut vbc = VbcCodegen::new().compile_module(&ast).unwrap();
        let touch = vbc.find_function_by_name("touch").unwrap();
        let entry = vbc.find_function_by_name("main").unwrap();
        let slot = I::RefLocal {
            dst: Reg(2),
            src: Reg(0),
        };
        let object = I::RefObj {
            dst: Reg(2),
            src: Reg(0),
        };
        let call = I::Call {
            dst: Reg(3),
            func_id: touch.0,
            args: RegRange::new(Reg(2), 1),
        };
        let mut caller = List::from_iter([
            I::NewList {
                dst: Reg(0),
                capacity_hint: 1,
            },
            I::LoadI {
                dst: Reg(1),
                value: 7,
            },
            I::ListPush {
                list: Reg(0),
                val: Reg(1),
            },
            if matches!(input, Input::Object) {
                object.clone()
            } else {
                slot
            },
            call.clone(),
        ]);
        if matches!(input, Input::ConflictingCall) {
            caller.push(object);
            caller.push(call);
        }
        caller.push(I::Ret { value: Reg(3) });
        install(&mut vbc, entry, caller);

        let length = I::Len {
            dst: Reg(1),
            arr: Reg(0),
            type_hint: 1,
        };
        let mut consumer = List::from_iter([
            length.clone(),
            I::LoadFalse { dst: Reg(2) },
            I::CvtBI {
                dst: Reg(3),
                src: Reg(2),
            },
        ]);
        if opaque {
            // Popcnt of zero keeps the same index without touching r0.
            consumer.push(I::ArithExtended {
                sub_op: verum_vbc::instruction::ArithSubOpcode::Popcnt.to_byte(),
                operands: vec![3, 3],
            });
        }
        if matches!(input, Input::Reassigned) {
            consumer.push(I::NewList {
                dst: Reg(4),
                capacity_hint: 1,
            });
            consumer.push(I::ListPush {
                list: Reg(4),
                val: Reg(1),
            });
            consumer.push(I::Mov {
                dst: Reg(0),
                src: Reg(4),
            });
        }
        consumer.extend([
            I::SetE {
                arr: Reg(0),
                idx: Reg(3),
                value: Reg(1),
            },
            I::GetE {
                dst: Reg(5),
                arr: Reg(0),
                idx: Reg(3),
            },
            length,
            I::Ret { value: Reg(5) },
        ]);
        install(&mut vbc, touch, consumer);

        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("list_cells").with_debug_info(false),
        );
        lower.lower_module(&vbc).unwrap();
        lower.verify().unwrap();
        let function = lower.module().get_function("touch").unwrap();
        let body = function.print_to_string();
        let ir = body.to_str().unwrap();
        let count = |prefix: &str| {
            ir.lines()
                .filter(|line| line.trim_start().starts_with(prefix))
                .count()
        };
        assert_eq!(count("%reference_value_load"), loads, "{input:?} {ir}");
        assert_eq!(count("%reference_value_view"), 4 - loads, "{input:?} {ir}");
        let main = lower.module().get_function("verum_main").unwrap();
        let caller = main.print_to_string();
        let ir = caller.to_str().unwrap();
        assert_eq!(
            ir.lines()
                .filter(|line| line.trim_start().starts_with("%reference_value_load"))
                .count(),
            caller_loads,
            "{input:?} opaque={opaque} {ir}"
        );
        let mut calls = ir.lines().filter_map(|line| {
            line.split_once("@touch(i64 ")
                .map(|(_, arg)| arg.starts_with("%reference_value_load"))
        });
        assert_eq!(calls.next(), Some(caller_loads == 1), "{input:?} {ir}");
        if matches!(input, Input::ConflictingCall) {
            assert_eq!(calls.next(), Some(false), "{input:?} {ir}");
        }
        assert_eq!(calls.next(), None, "{input:?} {ir}");
    }
}
