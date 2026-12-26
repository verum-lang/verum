//! Native CallR needs proof of a bare declaration, including at CFG joins.
//! No negative case executes an untrusted function pointer.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, VbcModule,
    bytecode::encode_instruction,
    instruction::RegRange,
    module::{CallingConvention, Constant, ParamDescriptor},
};

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[path = "support/native_library.rs"]
mod native_library;

fn load(index: u32) -> I {
    I::LoadK {
        dst: Reg(1),
        const_id: index,
    }
}

fn image(prefix: impl IntoIterator<Item = I>) -> VbcModule {
    let mut module = VbcModule::new("bare_calls".into());
    for (index, name) in ["identity", "other"].into_iter().enumerate() {
        let mut f = FunctionDescriptor::new(module.intern_string(name));
        f.id = FunctionId(index as u32);
        f.register_count = 1;
        f.params.push(ParamDescriptor {
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.instructions = Some(vec![I::Ret { value: Reg(0) }]);
        f.bytecode_offset = module.bytecode.len() as u32;
        encode_instruction(&I::Ret { value: Reg(0) }, &mut module.bytecode);
        f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
        module.add_constant(Constant::Function(f.id));
        module.add_function(f);
    }
    let mut caller = FunctionDescriptor::new(module.intern_string("probe"));
    caller.id = FunctionId(2);
    caller.register_count = 5;
    caller.return_type = TypeRef::Concrete(TypeId::INT);
    caller.instructions = Some(
        prefix
            .into_iter()
            .chain([
                I::LoadI {
                    dst: Reg(2),
                    value: 73,
                },
                I::CallR {
                    dst: Reg(0),
                    func: Reg(1),
                    argc: 1,
                },
                I::Ret { value: Reg(0) },
            ])
            .collect(),
    );
    caller.bytecode_offset = module.bytecode.len() as u32;
    for op in caller.instructions.as_ref().unwrap() {
        encode_instruction(op, &mut module.bytecode);
    }
    caller.bytecode_length = module.bytecode.len() as u32 - caller.bytecode_offset;
    module.add_function(caller);
    module.header.constant_pool_count = module.constants.len() as u32;
    module.header.function_table_count = module.functions.len() as u32;
    module
}

fn reject(module: VbcModule, why: &str) {
    let context = Context::create();
    let mut native = VbcToLlvmLowering::new(&context, LoweringConfig::debug("callr"));
    let error = native.lower_module(&module).unwrap_err().to_string();
    assert!(error.contains("CallR") && error.contains(why), "{error}");
    assert!(
        !native
            .module()
            .print_to_string()
            .to_string()
            .contains("callr_result")
    );
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn moved_bare_reference_calls_the_declared_body_with_the_adjacent_argument() {
    let module = image([
        I::LoadK {
            dst: Reg(4),
            const_id: 0,
        },
        I::Mov {
            dst: Reg(1),
            src: Reg(4),
        },
        I::LoadI {
            dst: Reg(4),
            value: 0,
        },
    ]);
    assert_probe(module);
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn assert_probe(module: VbcModule) {
    let mut vm =
        verum_vbc::interpreter::Interpreter::try_new_validated(module.clone().into()).unwrap();
    assert_eq!(
        vm.execute_function(FunctionId(2)).unwrap().try_as_i64(),
        Some(73)
    );
    native_library::with_library(&module, &[("probe", "invoke_probe")], |lib| {
        // SAFETY: probe has no parameters and returns an Int in the native word ABI.
        let result = unsafe {
            lib.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe")
                .unwrap()()
        };
        assert_eq!(result, 73);
    });
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn an_ordinary_function_constant_cannot_become_a_math_intrinsic_by_name() {
    let mut module = image([load(0)]);
    module.functions[0].name = module.intern_string("ilog2");
    assert_probe(module);
}

#[test]
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn an_ordinary_function_constant_cannot_become_a_pointer_builtin_by_name() {
    let mut module = image([load(0)]);
    module.functions[0].name = module.intern_string("null_ptr");
    assert_probe(module);
}

#[test]
fn a_bare_call_preserves_the_selected_native_convention() {
    let mut module = image([load(0)]);
    module.functions[0].calling_convention = CallingConvention::Win64;
    let context = Context::create();
    let mut native = VbcToLlvmLowering::new(&context, LoweringConfig::debug("callr"));
    native.lower_module(&module).unwrap();
    let ir = native
        .module()
        .get_function("probe")
        .unwrap()
        .print_to_string()
        .to_string();
    assert!(ir.contains("call win64cc i64 @identity("), "{ir}");
    for convention in [CallingConvention::Naked, CallingConvention::Interrupt] {
        module.functions[0].calling_convention = convention;
        reject(module.clone(), "ordinary calling convention");
    }
}

#[test]
fn a_generated_runtime_body_cannot_replace_a_bare_reference() {
    let mut module = image([load(0)]);
    module.functions[0].name = module.intern_string("Generator.next");
    reject(module, "generator forward");
}

#[test]
fn a_same_named_sibling_cannot_supply_a_slot_address_for_an_integer_return() {
    // Check the decoded lowering input only. Never run a speculative load.
    let mut module = image([load(1)]);
    module.functions[1].name = module.functions[0].name;
    module.functions[0].register_count = 2;
    module.functions[0].instructions = Some(vec![
        I::CbgrExtended {
            sub_op: verum_vbc::instruction::CbgrSubOpcode::RefField.to_byte(),
            operands: vec![1, 0, 0],
        },
        I::Ret { value: Reg(1) },
    ]);
    let caller = module.functions[2].instructions.as_mut().unwrap();
    caller.insert(
        caller.len() - 1,
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
    );
    let context = Context::create();
    let mut native = VbcToLlvmLowering::new(&context, LoweringConfig::debug("callr"));
    native.lower_module(&module).unwrap();
    let ir = native
        .module()
        .get_function("probe")
        .unwrap()
        .print_to_string()
        .to_string();
    assert!(
        !ir.contains("ret_slot_load") && ir.contains("call i64 @identity"),
        "{ir}"
    );
}

fn diamond(right: I) -> VbcModule {
    image([
        I::LoadTrue { dst: Reg(0) },
        I::JmpIf {
            cond: Reg(0),
            offset: 3,
        },
        load(0),
        I::Jmp { offset: 2 },
        right,
    ])
}

#[test]
fn all_predecessors_must_choose_the_same_bare_declaration() {
    let context = Context::create();
    let mut native = VbcToLlvmLowering::new(&context, LoweringConfig::debug("callr"));
    native.lower_module(&diamond(load(0))).unwrap();
    let ir = native
        .module()
        .get_function("probe")
        .unwrap()
        .print_to_string()
        .to_string();
    assert!(
        ir.contains("@identity(") && !ir.contains("callr_result"),
        "{ir}"
    );
    reject(diamond(load(1)), "no unique");
    reject(
        diamond(I::LoadI {
            dst: Reg(1),
            value: 1,
        }),
        "no unique",
    );
    reject(
        image([
            load(0),
            I::LoadTrue { dst: Reg(0) },
            I::JmpIf {
                cond: Reg(0),
                offset: 3,
            },
            load(1),
            I::Jmp { offset: -2 },
        ]),
        "no unique",
    );
}

#[test]
fn dynamic_inputs_closures_aliases_and_recovery_have_no_raw_authority() {
    let mut input = image([]);
    input.functions[2]
        .params
        .resize_with(2, ParamDescriptor::default);
    reject(input, "no unique");
    reject(
        image([I::NewClosure {
            dst: Reg(1),
            func_id: 0,
            captures: vec![],
            owns_captures: false,
            capture_types: None,
            lexical_types: vec![],
        }]),
        "no unique",
    );
    reject(
        image([
            I::RefMut {
                dst: Reg(3),
                src: Reg(1),
            },
            load(0),
            I::DerefMut {
                ref_reg: Reg(3),
                value: Reg(4),
            },
        ]),
        "no unique",
    );
    reject(
        image([
            I::RefMut {
                dst: Reg(3),
                src: Reg(1),
            },
            load(0),
        ]),
        "no unique",
    );
    reject(
        image([
            load(0),
            I::Spawn {
                dst: Reg(3),
                func_id: 1,
                lexical_types: vec![],
                args: RegRange::new(Reg(4), 1),
            },
        ]),
        "no unique",
    );
    reject(
        image([
            load(0),
            I::TryBegin { handler_offset: 2 },
            I::Throw { error: Reg(4) },
        ]),
        "no unique",
    );
}

#[test]
fn a_known_function_id_still_requires_an_exact_callable_frame() {
    let mut wrong = image([load(0)]);
    wrong.functions[0].params.clear();
    reject(wrong, "argument count");
    let mut short = image([load(0)]);
    short.functions[0].register_count = 0;
    reject(short, "argument count");
    let mut caller = image([load(0)]);
    caller.functions[2].register_count = 2;
    reject(caller, "caller frame");
    let mut family = image([load(0)]);
    family.functions[0].is_generic = true;
    reject(family, "monomorphic");
    let mut closure = image([load(0)]);
    closure.functions[0].closure_capture_count = Some(0);
    reject(closure, "monomorphic");
    let mut owned = image([load(0)]);
    owned.functions[0].has_source_body = true;
    owned.functions[0].owned_value_parameters = true;
    reject(owned, "incompatible owned parameter calling conventions");
    let mut relocated = image([load(0)]);
    relocated.functions[2].func_id_base = 1;
    reject(relocated, "different declaration");
}
