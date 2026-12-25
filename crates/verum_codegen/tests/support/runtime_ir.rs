//! Inspect the actual private runtime definitions in a lowered module.
use verum_llvm::{
    module::{Linkage, Module},
    types::FunctionType,
    values::{AnyValue, FunctionValue, InstructionOpcode},
};

pub fn internal_definition<'ctx>(
    module: &Module<'ctx>,
    name: &str,
    abi: FunctionType<'ctx>,
) -> FunctionValue<'ctx> {
    let f = module
        .get_function(name)
        .unwrap_or_else(|| panic!("missing {name}"));
    assert_ne!(f.count_basic_blocks(), 0, "{name} is only a declaration");
    assert_eq!(f.get_linkage(), Linkage::Internal, "{name}");
    assert_eq!(f.get_type(), abi, "{name}");
    f
}

/// Check the instruction, syscall number and any fixed arguments on the same
/// call. A constant in an unrelated block must not validate the kernel ABI.
pub fn assert_linux_syscall(
    function: FunctionValue<'_>,
    asm: &str,
    number: u64,
    args: &[(u32, u64)],
) {
    let mnemonic = format!(r#""{asm}""#);
    let matches = function
        .get_basic_block_iter()
        .flat_map(|block| block.get_instructions())
        .any(|call| {
            if call.get_opcode() != InstructionOpcode::Call {
                return false;
            }
            let constant = |index| {
                let value = call.get_operand(index)?.value()?;
                if !value.is_int_value() {
                    return None;
                }
                let value = value.into_int_value();
                if value.get_type().get_bit_width() != 64 {
                    return None;
                }
                value.get_zero_extended_constant()
            };
            constant(0) == Some(number)
                && args
                    .iter()
                    .all(|&(index, value)| constant(index + 1) == Some(value))
                && call
                    .print_to_string()
                    .to_str()
                    .unwrap()
                    .contains(mnemonic.as_str())
        });
    assert!(
        matches,
        "missing {asm} {number} with {args:?} in {}",
        function.print_to_string()
    );
}
