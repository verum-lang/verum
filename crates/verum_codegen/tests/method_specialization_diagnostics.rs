//! A missing specialization must identify the selected source method.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, verum_llvm::context::Context};

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn missing_witness_names_the_specialized_method_and_the_calling_instruction() {
    let wire = source_image::module(r#"
        type Cell<T> is { value: T };
        implement<T> Cell<T> { fn read_value(&self) -> T { self.value } }
        fn probe(cell: &Cell<Int>) -> Int { cell.read_value() }
    "#);
    let mut module = source_image::specialize(wire);
    // Local calls may have been rewritten to direct calls. Exercise the
    // declared CallM form carried by imported bodies, retaining the actual
    // method descriptor and its receipt from source specialization.
    use verum_vbc::instruction::{Instruction, Reg, RegRange};
    let probe = module.find_function_by_name("probe").unwrap();
    let row = module.specializations.iter().find(|row| {
        let target = module.get_function(row.generic_fn).unwrap();
        module.get_string(target.name).is_some_and(|name| name.ends_with("Cell.read_value"))
    }).expect("concrete method");
    let selector = module.get_function(row.generic_fn).unwrap().name;
    let args = row.type_args.to_vec();
    let chosen = module.witnessed_source_method(selector, 0, &args).unwrap().expect("selected");
    assert_eq!(chosen.0, row.generic_fn);
    let body = vec![
        Instruction::SetCallWitness { type_args: args },
        Instruction::CallM {
            dst: Reg(1), receiver: Reg(0), method_id: selector.0,
            args: RegRange { start: Reg(0), count: 0 },
        },
        Instruction::Ret { value: Reg(1) },
    ];
    let offset = module.bytecode.len() as u32;
    let length = verum_vbc::bytecode::encode_instructions_with_fixup(&body, &mut module.bytecode);
    let caller = &mut module.functions[probe.0 as usize];
    caller.register_count = caller.register_count.max(2);
    caller.bytecode_offset = offset;
    caller.bytecode_length = length as u32;
    caller.instructions = Some(body);
    let context = Context::create();
    let lower = |name| {
        VbcToLlvmLowering::new(&context, LoweringConfig::debug(name).with_debug_info(false))
    };
    lower("complete").lower_module(&module).expect("exact method present");
    assert!(!module.specializations.is_empty());
    module.specializations.clear();
    let error = lower("missing").lower_module(&module).expect_err("missing method").to_string();
    for detail in ["probe", "VBC instruction 1", "exact bound method", "Cell.read_value<Int>"] {
        assert!(error.contains(detail), "{error}");
    }
    assert!(!error.contains("FunctionId(") && !error.contains("TypeId("), "{error}");
}

/// Model an imported CallM without a bound generic witness. The receiver
/// declaration and the caller are real serialized VBC, not register guesses.
fn ordinary_method(selector: &str) -> verum_vbc::VbcModule {
    use verum_vbc::instruction::{Instruction, Reg, RegRange};
    let wire = source_image::module(
        r#"
        type Cell is { value: Int };
        fn probe(cell: &Cell) -> Int { cell.value }
        implement Cell { fn later_value(&self) -> Int { self.value } }
        fn main() -> Int { let cell = Cell { value: 73 }; probe(&cell) }
    "#,
    );
    let mut module = source_image::specialize(wire);
    let probe = module.find_function_by_name("probe").unwrap();
    let method_id = module.strings.intern(selector).0;
    let body = vec![
        Instruction::CallM {
            dst: Reg(1),
            receiver: Reg(0),
            method_id,
            args: RegRange {
                start: Reg(0),
                count: 0,
            },
        },
        Instruction::Ret { value: Reg(1) },
    ];
    let offset = module.bytecode.len() as u32;
    let length = verum_vbc::bytecode::encode_instructions_with_fixup(&body, &mut module.bytecode);
    let caller = module.get_function_mut(probe).unwrap();
    caller.register_count = caller.register_count.max(2);
    caller.bytecode_offset = offset;
    caller.bytecode_length = length as u32;
    caller.instructions = Some(body);
    module
}

#[test]
fn a_live_method_without_any_dispatch_candidate_refuses_an_executable() {
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("missing-method").with_debug_info(false),
    );
    let error = lower
        .lower_module(&ordinary_method("Cell.unavailable_value"))
        .expect_err("a known dispatch failure must not reach the linker")
        .to_string();
    for detail in [
        "probe",
        "VBC instruction 0",
        "CallM",
        "Cell.unavailable_value",
        "receiver r0",
        "no compiled candidate",
    ] {
        assert!(error.contains(detail), "{error}");
    }
}

#[test]
fn candidate_with_a_later_source_body_does_not_refuse_an_executable() {
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("late-method").with_debug_info(false),
    );
    lower
        .lower_module(&ordinary_method("Cell.later_value"))
        .expect("known later body");
    lower.module().verify().expect("well-formed dispatch");
}
