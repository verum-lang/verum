//! Use the same ordinary source program and wire mutation in both executors.
#[path = "canonical_drop.rs"]
mod canonical_drop;
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, Reg, TypeId, TypeRef, VbcModule,
    codegen::{CodegenConfig, VbcCodegen},
    instruction::RegRange,
};

pub const SOURCE: &str = r#"
module stored;
mount core.base.protocols.Drop;
type Token is { value: Int };
static mut DROPS: Int = 0;
implement Drop for Token { fn drop(&mut self) { unsafe { DROPS = DROPS + 1; } } }
type Hook is Off | On(fn(Int) -> Int);
static mut SELECTED: Hook = Hook.Off;
fn first(n: Int) -> Int { n + 3 }
fn second(n: Int) -> Int { n + 7 }
fn install(which: Bool) {
    if which { unsafe { SELECTED = Hook.On(first); } }
    else { unsafe { SELECTED = Hook.On(second); } }
}
fn install_captured(shift: Int) {
    let token = Token { value: shift };
    let callback: fn(Int) -> Int = |n: Int| n + token.value;
    unsafe { SELECTED = Hook.On(callback); }
}
fn invoke(n: Int) -> Int {
    match unsafe { SELECTED } {
        Hook.On(action) => action(n),
        Hook.Off => 1,
    }
}
fn main() -> Int {
    if invoke(0) != 1 { return 2; }
    install(true);
    if invoke(66) != 69 || invoke(67) != 70 { return 3; }
    install_captured(11);
    if invoke(10) != 21 || invoke(11) != 22 || unsafe { DROPS } != 1 { return 4; }
    install(false);
    if unsafe { DROPS } != 2 { return 5; }
    invoke(66)
}
"#;

#[derive(Clone, Copy)]
pub enum Change {
    None,
    WrongParameter,
    WrongResult,
    WrongArity,
    Legacy,
}

pub fn program(change: Change) -> VbcModule {
    let ast = Parser::new(SOURCE).parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("stored"));
    canonical_drop::initialize(&mut compiler);
    let mut module = compiler.compile_additional_module(&ast).unwrap();
    let id = module.find_function_by_name("stored.invoke").unwrap();
    let function = &mut module.functions[id.0 as usize];
    let ops = function.instructions.as_mut().unwrap();
    let call = ops
        .iter_mut()
        .find(|i| matches!(i, Instruction::CallClosureTyped { .. }))
        .expect("the stored function must carry its declared signature");
    let Instruction::CallClosureTyped {
        dst,
        closure,
        args,
        type_ref,
    } = call
    else {
        unreachable!()
    };
    let TypeRef::Function {
        params,
        return_type,
        ..
    } = type_ref
    else {
        unreachable!()
    };
    assert_eq!(params.as_slice(), &[TypeRef::Concrete(TypeId::INT)]);
    assert_eq!(**return_type, TypeRef::Concrete(TypeId::INT));
    match change {
        Change::None => return module,
        Change::WrongParameter => params[0] = TypeRef::Concrete(TypeId::BOOL),
        Change::WrongResult => **return_type = TypeRef::Concrete(TypeId::BOOL),
        Change::WrongArity => *args = RegRange::new(Reg(0), 0),
        Change::Legacy => {
            *call = Instruction::CallClosure {
                dst: *dst,
                closure: *closure,
                args: *args,
            }
        }
    }
    let mut bytes = Vec::new();
    verum_vbc::bytecode::encode_instructions_with_fixup(ops, &mut bytes);
    function.bytecode_offset = module.bytecode.len() as u32;
    function.bytecode_length = bytes.len() as u32;
    module.bytecode.extend_from_slice(&bytes);
    module
}

pub fn wire(module: &VbcModule) -> VbcModule {
    let bytes = verum_vbc::serialize::serialize_module(module).unwrap();
    verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()
}

pub fn generic_field_program() -> VbcModule {
    let ast = Parser::new(include_str!("generic_callable_field.vr")).parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new("stored")).compile_module(&ast).unwrap()
}

#[derive(Clone, Copy, Debug)]
pub enum NestedFormation {
    Valid,
    WrongInput,
    WrongOutput,
    Unissued,
    Borrowed,
}

pub fn nested_program(change: NestedFormation) -> VbcModule {
    let source = Parser::new(include_str!("nested_stored_callable.vr"))
        .parse_module()
        .unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("stored"));
    canonical_drop::initialize(&mut compiler);
    let mut module = compiler.compile_additional_module(&source).unwrap();
    if matches!(change, NestedFormation::Valid) {
        return module;
    }
    let make = module.find_function_by_name("stored.make").unwrap();
    let plain = module.find_function_by_name("stored.plain").unwrap();
    let wrong_input = module.find_function_by_name("stored.wrong_input").unwrap();
    let wrong_output = module.find_function_by_name("stored.wrong_output").unwrap();
    let function = &mut module.functions[make.0 as usize];
    let body = function.instructions.as_mut().unwrap();
    let mut changed = 0;
    for instruction in body.iter_mut() {
        let Instruction::NewClosure {
            dst,
            func_id,
            captures,
            owns_captures,
            ..
        } = instruction
        else {
            continue;
        };
        if matches!(change, NestedFormation::Borrowed) && !captures.is_empty() {
            assert!(*owns_captures);
            *owns_captures = false;
        } else if *func_id == plain.0 {
            match change {
                NestedFormation::WrongInput => *func_id = wrong_input.0,
                NestedFormation::WrongOutput => *func_id = wrong_output.0,
                NestedFormation::Unissued => *instruction = Instruction::LoadUnit { dst: *dst },
                _ => continue,
            }
        } else {
            continue;
        }
        changed += 1;
    }
    assert_eq!(changed, 1, "{change:?}");
    let mut bytes = Vec::new();
    verum_vbc::bytecode::encode_instructions_with_fixup(body, &mut bytes);
    function.bytecode_offset = module.bytecode.len() as u32;
    function.bytecode_length = bytes.len() as u32;
    module.bytecode.extend_from_slice(&bytes);
    module
}
