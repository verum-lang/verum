use super::*;
use crate::llvm::target_settings::TargetSettings;
use verum_llvm::{context::Context, targets::TargetTriple};

// dst:reg, fn_id:u32, signature_idx:u32. The low byte of the function ID
// deliberately names a register containing a decoy, never a callback.
const OPERANDS: &[u8] = &[3, 4, 3, 2, 1, 5, 0, 0, 0];
const TRIPLE: &str = "x86_64-unknown-linux-gnu";

#[test]
fn callback_signature_requires_a_machine_even_when_the_triple_is_present() {
    let context = Context::create();
    let module = context.create_module("callback_missing_machine");
    module.set_triple(&TargetTriple::create(TRIPLE));
    let function = module.add_function("probe", context.void_type().fn_type(&[], false), None);
    let mut ctx = FunctionContext::new(&context, &module, function, "probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    let before = module.print_to_string().to_string();
    let error = lower_ffi_extended(&mut ctx, SystemSubOpcode::CreateCallback as u8, OPERANDS)
        .expect_err("the triple cannot establish the code pointer address space");
    assert!(
        error
            .to_string()
            .contains("function pointer needs a target machine")
    );
    assert_eq!(module.print_to_string().to_string(), before);
}

#[test]
fn create_callback_aborts_instead_of_passing_an_arbitrary_register_to_c() {
    let settings = TargetSettings::resolve(Some(TRIPLE), None, None).unwrap();
    let machine = settings.machine().unwrap();
    let context = Context::create();
    let module = context.create_module("callback_flat_machine");
    let layout = TargetSettings::machine_layout(&machine, &context).unwrap();
    module.set_triple(&machine.get_triple());
    module.set_data_layout(&machine.get_target_data().get_data_layout());
    let function = module.add_function("probe", context.void_type().fn_type(&[], false), None);
    let mut ctx = FunctionContext::new(&context, &module, function, "probe");
    ctx.target_machine = Some(&machine);
    ctx.target_layout = Some(&layout);
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    ctx.set_register(4, context.i64_type().const_int(0xDEAD, false).into());

    // The callback can occur in an unused stdlib body. A missing signature
    // traps at the formation site before any address can be observed.
    lower_ffi_extended(&mut ctx, SystemSubOpcode::CreateCallback as u8, OPERANDS).unwrap();
    let dst = ctx.get_register(3).unwrap();
    assert!(dst.is_pointer_value() && dst.into_pointer_value().is_null());
    ctx.builder().build_return(None).unwrap();
    module.verify().unwrap();
    let ir = module.print_to_string().to_string();
    assert!(
        ir.contains("call void @verum_panic(")
            && ir.contains("CreateCallback")
            && ir.contains("16909060"),
        "{ir}"
    );
}
