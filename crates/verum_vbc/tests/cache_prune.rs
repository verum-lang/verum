//! Fail-closed tests for conservative VEX1 reachability cache pruning (T6605).

use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::cache_prune::prune_for_interpreter_cache_with_stats;
use verum_vbc::deserialize::deserialize_module;
use verum_vbc::instruction::{BinaryIntOp, Instruction, LayoutProperty, Reg, RegRange, TypeInspection};
use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::serialize::{serialize_interpreter_cache, serialize_module};
use verum_vbc::types::{DeclaredTypeLayout, TypeDescriptor, TypeId, TypeKind, TypeRef};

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

// TypeLayout retains the owner. Only the hook pass discovers its clone body,
// which in turn supplies the only reference to the inspected type.
fn through_clone_hook(name: &str, dynamic: bool) -> VbcModule {
    let mut module = VbcModule::new("hook_prune".into());
    let owner = add_dummy_type(&mut module, "Owner");
    let payload = add_dummy_type(&mut module, "Payload");
    let reflect = Instruction::MetaReflect { dst: Reg(0), type_id: payload.0 };
    let result = Instruction::LoadI { dst: Reg(0), value: 42 };
    let ret = Instruction::Ret { value: Reg(0) };
    // A method needs a receiver. Its name alone cannot exclude it.
    let method = add_fn(
        &mut module,
        "core.test.Value.main",
        1,
        &[reflect.clone(), result.clone(), ret.clone()],
    );
    module.functions[method.0 as usize].parent_type = Some(owner);
    add_fn(&mut module, "dead", 1, &[result.clone(), ret.clone()]);
    let inspect = if dynamic {
        reflect
    } else {
        Instruction::TypeInspect {
            dst: Reg(0),
            type_ref: TypeRef::Concrete(payload),
            query: TypeInspection::Name,
        }
    };
    let hook = add_fn(&mut module, name, 1, &[inspect, result, ret.clone()]);
    module.types[0].clone_fn = Some(hook.0);
    module.types[0].declared_layout = Some(DeclaredTypeLayout { size: 8, alignment: 8 });
    let layout = Instruction::TypeLayout {
        dst: Reg(0),
        type_ref: TypeRef::Concrete(owner),
        property: LayoutProperty::Size,
    };
    add_fn(&mut module, "main", 1, &[layout, ret]);
    module
}

#[test]
fn a_free_core_entry_with_reflection_blocks_pruning_even_with_a_bare_main() {
    let mut source = through_clone_hook("copy_owner", false);
    source.functions[0].parent_type = None;
    let module = finalize(&source);
    verum_vbc::validate::validate_module(&module).unwrap();
    assert!(prune_for_interpreter_cache_with_stats(&module, 4).is_none());
}

#[test]
fn scans_only_new_hook_bodies_and_preserves_exact_wire() {
    let mut source = through_clone_hook("copy_owner", false);
    // A second hook may refer back to an already checked entry.
    source.types[1].clone_fn = source.types[0].clone_fn;
    let module = finalize(&source);
    assert!(module.functions.iter().all(|f| f.instructions.is_none()));
    let root = verum_vbc::reachability::analyze_with_roots(&module, &[3]).unwrap();
    assert_eq!(root.reachable_ids.len(), 1);
    let (mut pruned, stats) = prune_for_interpreter_cache_with_stats(&module, 4).unwrap();
    // The internal scan-count assertion must see exactly these two bodies.
    assert!(pruned.functions.iter().all(|f| f.bytecode_length > 0));
    assert_eq!(stats.functions_after, 2);
    assert_eq!(stats.types_after, 2);
    assert_eq!(pruned.types[0].clone_fn, Some(0));
    assert_eq!(pruned.types[1].clone_fn, Some(0));
    // No call operands change in these two bodies. Only descriptor IDs move.
    let start = module.functions[2].bytecode_offset as usize;
    assert_eq!(pruned.bytecode.as_slice(), &module.bytecode[start..]);
    let bytes = serialize_interpreter_cache(&mut pruned).unwrap();
    let mut image = InterpreterImage::decode_cache(&bytes).unwrap();
    assert_eq!(image.module().find_function_by_name("main"), Some(FunctionId(1)));
    image.prepare_dispatch();
    let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
    assert_eq!(vm.execute_function(FunctionId(1)).unwrap().as_i64(), 8);
}

#[test]
fn dynamic_access_reached_only_from_a_hook_still_blocks_pruning() {
    for module in [
        through_clone_hook("copy_owner", true),
        through_clone_hook("script_engine_eval", false),
    ] {
        assert!(prune_for_interpreter_cache_with_stats(&finalize(&module), 4).is_none());
    }
}

#[test]
fn a_second_unscanned_hook_cannot_be_silently_dropped() {
    for dynamic in [false, true] {
        let mut source = through_clone_hook("copy_owner", false);
        let probe = if dynamic {
            Instruction::MetaReflect { dst: Reg(0), type_id: source.types[1].id.0 }
        } else {
            Instruction::LoadUnit { dst: Reg(0) }
        };
        let late = add_fn(
            &mut source,
            "copy_payload",
            1,
            &[
                probe,
                Instruction::LoadI { dst: Reg(0), value: 42 },
                Instruction::Ret { value: Reg(0) },
            ],
        );
        source.types[1].clone_fn = Some(late.0);
        let module = finalize(&source);
        verum_vbc::validate::validate_module(&module).unwrap();
        assert!(prune_for_interpreter_cache_with_stats(&module, 4).is_none());
    }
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

mod cache_entries {
    use super::*;
    use verum_vbc::module::{EntryMain, ParamDescriptor};

    fn program(entries: &[(&str, i64)]) -> VbcModule {
        let mut module = VbcModule::new("entry_roots".into());
        // Force the IDs in both execution and diagnostics to change.
        for &(name, value) in [("dead", 7), ("not__verum_script_main", 8)]
            .iter()
            .chain(entries)
        {
            add_fn(
                &mut module,
                name,
                2,
                &[
                    Instruction::LoadI { dst: Reg(0), value },
                    Instruction::Ret { value: Reg(0) },
                ],
            );
        }
        module
    }

    fn compact(module: &VbcModule) -> InterpreterImage {
        let (mut pruned, _) = prune_for_interpreter_cache_with_stats(module, 4).unwrap();
        let bytes = serialize_interpreter_cache(&mut pruned).unwrap();
        InterpreterImage::decode_cache(&bytes).unwrap()
    }

    fn execute_selected(mut image: InterpreterImage) -> i64 {
        image.prepare_dispatch();
        let EntryMain::Unique { index } = image.module().entry_main() else {
            panic!("expected a unique script entry");
        };
        let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
        vm.execute_function(FunctionId(index as u32))
            .unwrap()
            .as_i64()
    }

    #[test]
    fn script_result_survives_vex1_even_with_dependency_main() {
        for wrapper in ["app.__verum_script_main", "__verum_script_main"] {
            let mut module = program(&[
                ("core.other.main", 9),
                ("main", 11),
                ("app.main", 13),
                (wrapper, 42),
            ]);
            // Exercise the production threshold and serializer used by both CLI caches.
            for id in 0..verum_vbc::cache_prune::DEFAULT_MIN_PRUNE_FUNCTIONS {
                add_fn(
                    &mut module,
                    &format!("unused_{id}"),
                    1,
                    &[
                        Instruction::LoadI { dst: Reg(0), value: 7 },
                        Instruction::Ret { value: Reg(0) },
                    ],
                );
            }
            let original = InterpreterImage::decode(&serialize_module(&module).unwrap()).unwrap();
            let mut linked = original.module().as_ref().clone();
            let bytes = verum_vbc::serialize::serialize_pruned_interpreter_cache(&mut linked).unwrap();
            let image = InterpreterImage::decode_cache(&bytes).unwrap();
            assert_eq!(execute_selected(original), 42, "{wrapper}");
            assert_eq!(image.module().functions.len(), 4, "expected real pruning");
            // Explicit owners remain selectable independently of script priority.
            for (index, name) in ["core.other.main", "main", "app.main"].into_iter().enumerate() {
                assert_eq!(
                    image.module().entry_main_for(Some(name)),
                    EntryMain::Unique { index },
                    "{name}"
                );
            }
            assert_eq!(execute_selected(image), 42, "{wrapper}");
        }
    }

    #[test]
    fn script_ties_report_both_candidates_with_remapped_ids() {
        for first in ["__verum_script_main", "left.__verum_script_main"] {
            let other = "right.__verum_script_main";
            let module = finalize(&program(&[(first, 1), (other, 2), ("main", 3)]));
            let ambiguity = |index: usize| EntryMain::Ambiguous {
                candidates: vec![
                    format!("{first} (function #{index})"),
                    format!("{other} (function #{})", index + 1),
                ],
            };
            assert_eq!(module.entry_main(), ambiguity(2));
            assert_eq!(compact(&module).module().entry_main(), ambiguity(0));
        }
    }

    #[test]
    fn only_abi_eligible_free_entries_seed_the_cache() {
        let mut module = program(&[
            ("core.test.Value.main", 1),
            ("Value.__verum_script_main", 2),
            ("wrong.__verum_script_main", 3),
            ("shim.main", 4),
            ("app.__verum_script_main", 5),
        ]);
        let owner = add_dummy_type(&mut module, "Value");
        module.functions[2].parent_type = Some(owner);
        module.functions[3].parent_type = Some(owner);
        for (idx, elem) in [(4, TypeId::INT), (5, TypeId::INT), (6, TypeId::TEXT)] {
            module.functions[idx].params.push(ParamDescriptor {
                type_ref: TypeRef::Instantiated {
                    base: TypeId::LIST,
                    args: vec![TypeRef::Concrete(elem)],
                },
                ..Default::default()
            });
        }
        let module = finalize(&module);
        assert_eq!(module.entry_main(), EntryMain::Unique { index: 6 });
        let image = compact(&module);
        assert_eq!(image.module().functions.len(), 1);
        assert_eq!(image.module().entry_main(), EntryMain::Unique { index: 0 });
        assert_eq!(
            image
                .module()
                .entry_main_for(Some("app.__verum_script_main")),
            EntryMain::Unique { index: 0 }
        );
    }

    #[test]
    fn a_free_core_main_still_competes_with_a_qualified_main() {
        let module = finalize(&program(&[("core.sample.main", 1), ("app.main", 2)]));
        let tie = EntryMain::Ambiguous {
            candidates: vec!["core.sample.main".into(), "app.main".into()],
        };
        assert_eq!(module.entry_main(), tie);
        assert_eq!(compact(&module).module().entry_main(), tie);
    }
}
