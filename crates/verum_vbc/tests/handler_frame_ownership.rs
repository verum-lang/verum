//! Handler addresses are local to an invocation, even across tail replacement.
use verum_vbc::{
    FunctionDescriptor, FunctionId, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{Instruction as I, Reg, RegRange},
    interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

fn append(module: &mut VbcModule, name: &str, body: &[I]) {
    let mut f = FunctionDescriptor::new(module.intern_string(name));
    f.id = FunctionId(module.functions.len() as u32);
    f.register_count = 2;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.semantic_return = Some(f.return_type.clone());
    f.semantic_params = Some(Default::default());
    f.has_source_body = true;
    f.bytecode_offset = module.bytecode.len() as u32;
    encode_instructions_with_fixup(body, &mut module.bytecode);
    f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
    module.add_function(f);
    module.header.function_table_count = module.functions.len() as u32;
}

fn loaded(callee: &[I]) -> Interpreter {
    let mut module = VbcModule::new("ownership".into());
    append(
        &mut module,
        "ownership.outer",
        &[
            I::TryBegin { handler_offset: 4 },
            I::Call {
                dst: Reg(0),
                func_id: 1,
                args: RegRange::default(),
            },
            I::LoadI {
                dst: Reg(0),
                value: 42,
            },
            I::Throw { error: Reg(0) },
            I::GetException { dst: Reg(1) },
            I::Ret { value: Reg(1) },
        ],
    );
    append(&mut module, "ownership.inner", callee);
    append(
        &mut module,
        "ownership.thrower",
        &[
            I::LoadI {
                dst: Reg(0),
                value: 73,
            },
            I::Throw { error: Reg(0) },
        ],
    );
    let mut vm = InterpreterImage::decode(&serialize_module(&module).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.run_global_ctors().unwrap();
    vm
}

#[test]
fn leaving_two_protected_scopes_keeps_the_outer_handler_live() {
    // An early return lets outer throw 42. A tail replacement throws 73
    // itself. Neither transfer may enter the inner handler returning -1.
    for (transfer, expected) in [
        (I::Ret { value: Reg(0) }, 42),
        (
            I::TailCall {
                func_id: 2,
                args: RegRange::default(),
            },
            73,
        ),
    ] {
        let mut vm = loaded(&[
            I::LoadI {
                dst: Reg(0),
                value: 10,
            },
            I::TryBegin { handler_offset: 3 },
            I::TryBegin { handler_offset: 2 },
            transfer,
            I::GetException { dst: Reg(1) },
            I::LoadI {
                dst: Reg(0),
                value: -1,
            },
            I::Ret { value: Reg(0) },
        ]);
        for _ in 0..2 {
            let result = vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(result.try_as_i64(), Some(expected));
            assert!(vm.state.exception_handlers.is_empty());
        }
    }
}

#[test]
fn unmatched_try_end_in_loaded_code_cannot_consume_a_callers_handler() {
    let mut vm = loaded(&[
        I::TryEnd,
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::Ret { value: Reg(0) },
    ]);
    assert!(matches!(
        vm.execute_function(FunctionId(0)),
        Err(InterpreterError::InvalidBytecode { message, .. })
            if message.contains("TryEnd")
    ));
}
