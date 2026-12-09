use verum_fast_parser::Parser;
use verum_vbc::{Instruction, VbcModule, codegen::VbcCodegen};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Argument { Valid, Unissued, WrongSignature, Legacy }

pub fn program(argument: Argument) -> VbcModule {
    let source = include_str!("dynamic_callable_argument.vr");
    let ast = Parser::new(source).parse_module().unwrap();
    let mut image = VbcCodegen::new().compile_module(&ast).unwrap();
    if argument == Argument::Valid { return image; }
    let apply = image.find_function_by_name("stored_argument.apply").unwrap();
    let from_slot = image.find_function_by_name("stored_argument.from_slot").unwrap();
    let id = if argument == Argument::Legacy { apply } else { from_slot };
    let function = &mut image.functions[id.0 as usize];
    let ops = function.instructions.as_mut().unwrap();
    if argument == Argument::Legacy {
        let call = ops.iter_mut().find(|op| matches!(op, Instruction::CallClosureTyped { .. })).unwrap();
        let Instruction::CallClosureTyped { dst, closure, args, .. } = call else { unreachable!() };
        *call = Instruction::CallClosure { dst: *dst, closure: *closure, args: *args };
    } else {
        let (position, first_arg) = ops.iter().enumerate().find_map(|(index, op)| match op {
            Instruction::Call { func_id, args, .. } if *func_id == apply.0 => Some((index, args.start)),
            _ => None,
        }).expect("ordinary call to apply");
        let record = ops[..position].iter().find_map(|op| match op {
            Instruction::GetF { obj, field_idx: 0, .. } => Some(*obj), _ => None,
        }).expect("ordinary field was read");
        let publish = ops[..position].iter_mut().rev().find(|op|
            matches!(op, Instruction::Mov { dst, .. } if *dst == first_arg))
            .expect("first argument was placed in the call frame");
        *publish = match argument {
            Argument::Unissued => Instruction::LoadUnit { dst: first_arg },
            Argument::WrongSignature => Instruction::GetF { dst: first_arg, obj: record, field_idx: 1 },
            _ => unreachable!(),
        };
    }
    function.bytecode_offset = image.bytecode.len() as u32;
    function.bytecode_length = verum_vbc::bytecode::encode_instructions_with_fixup(
        ops, &mut image.bytecode,
    ) as u32;
    image
}

pub fn wire(image: &VbcModule) -> VbcModule {
    verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(image).unwrap(),
    ).unwrap()
}
