use super::{Function, I, Reg, VbcModule, last_use};
use crate::{bytecode::encode_instructions_with_fixup, instruction::CbgrSubOpcode};

#[test]
fn indexed_step_rejects_a_hidden_capture_prefix_before_arguments() {
    let mut module = VbcModule::new("capture".into());
    let mut caller = Function::new(module.intern_string("consume"));
    let producer = Function::new(module.intern_string("produce"));
    caller.register_count = 7;
    caller.params.resize_with(2, Default::default);
    let start = module.bytecode.len();
    let result = Reg(3);
    let body = [
        I::IsVar {
            dst: Reg(4),
            value: result,
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(4),
            offset: 3,
        },
        I::GetVariantData {
            dst: Reg(5),
            variant: result,
            field: 0,
        },
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefListElement as u8,
            operands: vec![6, 1, 5, 1],
        },
        I::Ret { value: Reg(5) },
    ];
    caller.bytecode_offset = start as u32;
    caller.bytecode_length = encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
    let accepted = |f: &Function| last_use(&module, f, &producer, 0, result, 1, 1).is_some();
    assert!(accepted(&caller));
    // With a closure environment and one explicit argument, captures live
    // in r0..r2 and the first argument is r3, despite params.len() == 2.
    caller.closure_capture_count = Some(3);
    assert!(!accepted(&caller));
    caller.closure_capture_count = Some(0);
    assert!(!accepted(&caller));
}
