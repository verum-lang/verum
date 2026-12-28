//! The packed host ABI must come from VBC lowering, without handwritten attributes.
use verum_codegen::mlir::{
    GpuTarget, MlirCodegen, MlirConfig, MlirContext,
    jit::{JitConfig, JitEngine},
};
use verum_mlir::{ir::Module, packed_signatures};
use verum_vbc::{
    bytecode::encode_instruction,
    deserialize::deserialize_module_validated,
    instruction::{BinaryIntOp as Op, Instruction as I, Reg},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

fn append(module: &mut VbcModule, name: &str, params: &[TypeId], result: TypeId, body: &[I]) {
    let mut function = FunctionDescriptor::new(module.intern_string(name));
    function.id = FunctionId(module.functions.len() as u32);
    function.is_gpu_only = true;
    function.register_count = 3;
    function.return_type = TypeRef::Concrete(result);
    for &ty in params {
        function.params.push(ParamDescriptor {
            type_ref: TypeRef::Concrete(ty),
            ..Default::default()
        });
    }
    function.bytecode_offset = module.bytecode.len() as u32;
    for instruction in body {
        encode_instruction(instruction, &mut module.bytecode);
    }
    function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
    module.add_function(function);
    module.header.function_table_count = module.functions.len() as u32;
}

fn binary(op: Op) -> I {
    I::BinaryI {
        op,
        dst: Reg(1),
        a: Reg(0),
        b: Reg(1),
    }
}

fn host<'a>(
    owner: &'a MlirContext,
    image: &VbcModule,
) -> verum_codegen::mlir::error::Result<Module<'a>> {
    MlirCodegen::new(owner, MlirConfig::default())?.into_jit_module(image, GpuTarget::Cuda)
}

#[test]
fn single_file_source_exposes_the_actual_packed_entry_point() {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::VbcCodegen;

    let ast = Parser::new("@device(gpu) fn main() -> Int { 0 }")
        .parse_module()
        .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    let owner = MlirContext::new().unwrap();
    let module = host(&owner, &wire).unwrap();
    let jit = JitEngine::new(&module, JitConfig::new()).unwrap();
    jit.register_stdlib().unwrap();
    assert!(jit.has_packed_interface("main"));
    assert_eq!(jit.call_i64("main", &[]).unwrap(), 0);
    assert_eq!(jit.stats().summary().invocations, 1);
}

#[test]
fn wire_partition_executes_through_checked_packed_calls_only_on_request() {
    let mut image = VbcModule::new("packed".into());
    let a = Reg(0);
    let b = Reg(1);
    append(
        &mut image,
        "main",
        &[],
        TypeId::INT,
        &[
            I::LoadI { dst: a, value: 73 },
            I::LoadI { dst: b, value: 73 },
            binary(Op::Sub),
            I::Ret { value: b },
        ],
    );
    append(&mut image, "_start", &[], TypeId::UNIT, &[I::RetV]);
    append(
        &mut image,
        "subtract",
        &[TypeId::FLOAT; 2],
        TypeId::FLOAT,
        &[binary(Op::Sub), I::Ret { value: b }],
    );
    append(
        &mut image,
        "ratio",
        &[TypeId::INT],
        TypeId::INT,
        &[
            I::LoadI {
                dst: Reg(2),
                value: -1,
            },
            I::Mov {
                dst: b,
                src: Reg(2),
            },
            binary(Op::Div),
            I::Ret { value: b },
        ],
    );
    append(&mut image, "host_only", &[], TypeId::UNIT, &[I::RetV]);
    image.functions[4].is_gpu_only = false;
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    let owner = MlirContext::new().unwrap();
    let mut ordinary = MlirCodegen::new(&owner, MlirConfig::default()).unwrap();
    ordinary.lower_vbc_module(&wire, GpuTarget::Cuda).unwrap();
    ordinary.optimize().unwrap();
    assert!(
        packed_signatures(ordinary.module().unwrap())
            .unwrap()
            .is_empty()
    );
    let module = host(&owner, &wire).unwrap();
    let jit = JitEngine::new(&module, JitConfig::new()).unwrap();
    jit.register_stdlib().unwrap();
    assert!(jit.has_packed_interface("main"));
    assert!(jit.has_packed_interface("_start"));
    assert!(!jit.has_packed_interface("host_only"));
    assert!(!jit.has_packed_interface("_mlir_ciface_main"));
    assert!(jit.call_i64("subtract", &[12, 23]).is_err());
    assert!(jit.call_f64("subtract", &[2.5]).is_err());
    assert!(jit.call_void_safe("main", ()).is_err());
    assert!(jit.call_i64("_start", &[]).is_err());
    assert_eq!(jit.stats().summary().invocations, 0);
    assert_eq!(jit.call_i64("main", &[]).unwrap(), 0);
    jit.call_void_safe("_start", ()).unwrap();
    assert_eq!(jit.call_f64("subtract", &[1.25, 3.75]).unwrap(), -2.5);
    assert_eq!(jit.call_i64("ratio", &[i64::MIN]).unwrap(), i64::MIN);
    assert_eq!(jit.call_i64("ratio", &[11]).unwrap(), -11);
    assert_eq!(jit.stats().summary().invocations, 5);
}

#[test]
fn wire_cannot_forge_a_wrapper_or_publish_an_unchecked_divisor() {
    let owner = MlirContext::new().unwrap();
    let reject = |image: &VbcModule| {
        host(&owner, image)
            .err()
            .expect("unexpected JIT module")
            .to_string()
    };
    for name in ["_mlir_ciface_main", "_mlir_main", "llvm.trap", "a\0b"] {
        let mut image = VbcModule::new("conflict".into());
        append(&mut image, "main", &[], TypeId::UNIT, &[I::RetV]);
        append(&mut image, name, &[], TypeId::UNIT, &[I::RetV]);
        let error = reject(&image);
        assert!(error.contains("reserved JIT export"), "{error}");
    }
    for op in [Op::Div, Op::Mod, Op::UDiv, Op::UMod] {
        let b = Reg(1);
        for (replace, reason) in [
            (I::LoadI { dst: b, value: 0 }, "zero integer divisor"),
            (
                I::Mov {
                    dst: b,
                    src: Reg(0),
                },
                "proven nonzero",
            ),
        ] {
            let mut image = VbcModule::new("division".into());
            append(&mut image, "main", &[], TypeId::UNIT, &[I::RetV]);
            append(
                &mut image,
                "ratio",
                &[TypeId::INT],
                TypeId::INT,
                &[
                    I::LoadI { dst: b, value: 2 },
                    replace,
                    binary(op),
                    I::Ret { value: b },
                ],
            );
            let error = reject(&image);
            for fragment in ["ratio", "at pc", "divisor r1", reason] {
                assert!(error.contains(fragment), "{error}");
            }
        }
    }
}

#[test]
fn a_declaration_and_a_global_are_not_executable_interfaces() {
    let owner = MlirContext::new().unwrap();
    let module = Module::parse(
        owner.context(),
        r#"module {
        llvm.func @_mlir_ciface_external() -> i64
        llvm.mlir.global internal @_mlir_ciface_data(7 : i64) : i64
    }"#,
    )
    .unwrap();
    let jit = JitEngine::new(&module, JitConfig::new()).unwrap();
    for name in ["external", "data"] {
        assert!(!jit.has_packed_interface(name));
        assert!(jit.call_i64(name, &[]).is_err());
    }
    assert_eq!(jit.stats().summary().invocations, 0);
}
