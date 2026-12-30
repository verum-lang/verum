//! Fail-closed tests for conservative VEX1 reachability cache pruning (T6605).

use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::cache_prune::prune_for_interpreter_cache_with_stats;
use verum_vbc::deserialize::deserialize_module;
use verum_vbc::instruction::{BinaryIntOp, Instruction, Reg, RegRange};
use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::serialize::{serialize_interpreter_cache, serialize_module};
use verum_vbc::types::{TypeDescriptor, TypeId, TypeKind, TypeRef};

fn add_fn(module: &mut VbcModule, name: &str, reg_count: u16, body: &[Instruction]) -> FunctionId {
    let id = FunctionId(module.functions.len() as u32);
    let offset = module.bytecode.len() as u32;
    encode_instructions_with_fixup(body, &mut module.bytecode);
    let length = module.bytecode.len() as u32 - offset;
    let mut desc = FunctionDescriptor::new(module.intern_string(name));
    desc.id = id;
    desc.register_count = reg_count;
    desc.bytecode_offset = offset;
    desc.bytecode_length = length;
    desc.return_type = TypeRef::Concrete(TypeId::INT);
    module.add_function(desc)
}

fn add_dummy_type(module: &mut VbcModule, name: &str) -> TypeId {
    let id = TypeId(TypeId::FIRST_USER + module.types.len() as u32);
    let mut td = TypeDescriptor::default();
    td.id = id;
    td.name = module.intern_string(name);
    td.kind = TypeKind::Record;
    td.size = 8;
    td.alignment = 8;
    module.types.push(td);
    id
}

fn finalize(module: &VbcModule) -> VbcModule {
    let bytes = serialize_module(module).expect("serialize_module");
    deserialize_module(&bytes).expect("deserialize_module")
}

#[test]
fn prunes_unreachable_functions_and_types_while_preserving_exact_execution() {
    let mut module = VbcModule::new("prune_smoke".to_string());

    // 10 unreachable dead functions + 10 unreachable types before reachable ones
    // so dense FunctionId compaction MUST shift reachable IDs downward.
    for i in 0..10 {
        let _dead_tid = add_dummy_type(&mut module, &format!("DeadType{i}"));
        add_fn(
            &mut module,
            &format!("dead_fn_{i}"),
            2,
            &[
                Instruction::LoadI { dst: Reg(0), value: i },
                Instruction::Ret { value: Reg(0) },
            ],
        );
    }

    let live_tid = add_dummy_type(&mut module, "LiveType");
    let helper_id = add_fn(
        &mut module,
        "helper",
        4,
        &[
            Instruction::LoadI { dst: Reg(0), value: 21 },
            Instruction::LoadI { dst: Reg(1), value: 2 },
            Instruction::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instruction::Ret { value: Reg(2) },
        ],
    );

    // Main calls helper and references LiveType via New (or LoadI after).
    let main_id = add_fn(
        &mut module,
        "main",
        4,
        &[
            Instruction::New {
                dst: Reg(3),
                type_id: live_tid.0,
                field_count: 0,
            },
            Instruction::Call {
                dst: Reg(0),
                func_id: helper_id.0,
                args: RegRange {
                    start: Reg(1),
                    count: 0,
                },
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    assert_eq!(helper_id.0, 10);
    assert_eq!(main_id.0, 11);
    let module = finalize(&module);

    let (mut pruned, stats) =
        prune_for_interpreter_cache_with_stats(&module, 4).expect("should prune 10/12 dead fns");
    assert_eq!(stats.functions_before, 12);
    assert_eq!(stats.functions_after, 2);
    assert_eq!(stats.types_before, 11);
    assert_eq!(stats.types_after, 1);
    assert!(stats.bytecode_bytes_after < stats.bytecode_bytes_before);

    // Round-trip through strict VEX1 serialization + InterpreterImage::decode_cache
    // and execute `main` to verify remapped Call + sparse TypeId work identically.
    let bytes = serialize_interpreter_cache(&mut pruned).expect("serialize pruned VEX1");
    let mut image = InterpreterImage::decode_cache(&bytes).expect("strict decode_cache");
    image.prepare_dispatch();
    let new_main = image
        .module()
        .find_function_by_name("main")
        .expect("main preserved");
    assert_eq!(new_main.0, 1);
    let mut vm = image
        .instantiate(InterpreterConfig::default())
        .expect("instantiate");
    let result = vm.execute_function(new_main).expect("execute main");
    assert_eq!(result.as_i64(), 42);
}

#[test]
fn bails_out_conservatively_when_meta_reflect_is_reachable() {
    let mut module = VbcModule::new("reflect_bailout".to_string());
    for i in 0..10 {
        add_fn(
            &mut module,
            &format!("dead_{i}"),
            1,
            &[Instruction::LoadI { dst: Reg(0), value: i }, Instruction::Ret { value: Reg(0) }],
        );
    }
    let tid = add_dummy_type(&mut module, "Reflected");
    add_fn(
        &mut module,
        "main",
        2,
        &[
            Instruction::MetaReflect {
                dst: Reg(0),
                type_id: tid.0,
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    let module = finalize(&module);
    assert!(
        prune_for_interpreter_cache_with_stats(&module, 4).is_none(),
        "MetaReflect reachability must bail out fail-closed"
    );
}
