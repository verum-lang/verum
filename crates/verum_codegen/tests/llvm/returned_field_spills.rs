use super::*;
use crate::llvm::native_call::NativeArgument;
use verum_llvm::{
    context::Context,
    values::{AsValueRef, InstructionValue},
};
use verum_vbc::instruction::{CbgrSubOpcode, RegRange};

#[test]
fn a_slot_receiver_needs_a_proven_producer_consumer_and_exact_spill() {
    let ast = verum_fast_parser::Parser::new(
        "type Pair is { left: Int, right: Int };
         fn caller(pair: &Pair) -> Int { pair.right }
         fn read(cell: &Int) -> Int { *cell }",
    )
    .parse_module()
    .unwrap();
    let mut vbc = verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .unwrap();
    let caller = vbc.find_function_by_name("caller").unwrap();
    let read = vbc.find_function_by_name("read").unwrap();

    let context = Context::create();
    let module = context.create_module("field_spill");
    let word = context.i64_type();
    let signature = word.fn_type(&[word.into()], false);
    let reader = module.add_function("reader", signature, None);
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(reader, "entry"));
    let ptr = builder
        .build_int_to_ptr(
            reader.get_first_param().unwrap().into_int_value(),
            context.ptr_type(verum_llvm::AddressSpace::default()),
            "place",
        )
        .unwrap();
    let loaded = builder.build_load(word, ptr, "read").unwrap();
    builder.build_return(Some(&loaded)).unwrap();

    for case in [
        "field",
        "preloaded",
        "join",
        "adjusted",
        "write",
        "unselected",
        "ambiguous",
        "shared_spill",
        "other_call_input",
        "overwritten_spill",
    ] {
        let function = module.add_function(case, signature, None);
        builder.position_at_end(context.append_basic_block(function, "entry"));
        let field = function.get_first_param().unwrap();
        let slot = builder.build_alloca(word, "spill").unwrap();
        builder.build_store(slot, field).unwrap();
        let address = builder.build_ptr_to_int(slot, word, "address").unwrap();
        if case == "overwritten_spill" {
            builder.build_store(slot, word.const_zero()).unwrap();
        }
        if case == "shared_spill" {
            builder
                .build_call(reader, &[address.into()], "other")
                .unwrap();
        }
        let input = if case == "other_call_input" {
            field
        } else {
            address.into()
        };
        let call = builder
            .build_call(reader, &[input.into()], "result")
            .unwrap();
        builder
            .build_return(Some(&call.try_as_basic_value().basic().unwrap()))
            .unwrap();
        let spill = ArgumentView::TemporaryCell(1);
        let view = spill.after_field_selection(
            address.into(),
            if case == "adjusted" {
                field
            } else {
                address.into()
            },
        );
        let receipt = NativeCallReceipt {
            instruction: 3,
            destination: 2,
            call,
            arguments: List::from_iter([NativeArgument {
                view,
                value: address.into(),
            }]),
            result: None,
            result_view: ResultView::Word,
        };
        let mut edges = List::from_iter([(read.0, receipt.clone())]);
        if case == "ambiguous" {
            edges.push((read.0, receipt.clone()));
        }
        let mut calls = Map::from_iter([(caller.0, edges)]);
        if case != "unselected" {
            calls.insert(read.0, List::new());
        }
        vbc.get_function_mut(read).unwrap().instructions = Some(vec![
            I::ChkRef { ref_reg: Reg(0) },
            I::Deref {
                dst: Reg(1),
                ref_reg: Reg(0),
            },
            if case == "write" {
                I::DerefMut {
                    ref_reg: Reg(0),
                    value: Reg(1),
                }
            } else {
                I::Nop
            },
            I::Ret { value: Reg(1) },
        ]);
        vbc.get_function_mut(caller).unwrap().instructions = Some(vec![
            I::CbgrExtended {
                sub_op: CbgrSubOpcode::RefField.to_byte(),
                operands: vec![1, 0, 1],
            },
            I::JmpIf {
                cond: Reg(0),
                offset: 2,
            },
            if case == "join" {
                I::LoadI {
                    dst: Reg(1),
                    value: 42,
                }
            } else {
                I::Nop
            },
            I::CallM {
                dst: Reg(2),
                receiver: Reg(1),
                method_id: 3,
                args: RegRange::new(Reg(0), 0),
            },
            I::Ret { value: Reg(2) },
        ]);
        let sites = Map::from_iter([(
            caller.0,
            List::from_iter([ReferenceSite {
                instruction: 0,
                kind: ReferenceSiteKind::FieldOutput {
                    register: 1,
                    base: 0,
                    slot: case != "preloaded",
                },
                anchor: None,
            }]),
        )]);
        let facts = Analysis::new(&vbc, &calls, &sites).body(caller);
        let mut edits = List::new();
        if let Some(arguments) = facts
            .field_spills
            .get(&3)
            .and_then(|bodies| bodies.get(&read.0))
        {
            field_spills::plan(&receipt, arguments, &mut edits);
        }
        assert_eq!(edits.len(), usize::from(case == "field"), "{case}");
        field_spills::apply(edits).unwrap();
        // SAFETY: the selected call still belongs to the live module.
        let instruction = unsafe { InstructionValue::new(call.as_value_ref()) };
        let expected = if case == "field" { field } else { input };
        assert_eq!(
            instruction.get_operand(0).unwrap().value(),
            Some(expected),
            "{case}"
        );
        assert!(function.verify(true));
    }
}
