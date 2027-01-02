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

#[test]
fn live_type_pruning_drops_dead_nominal_methods_and_preserves_live_methods_and_deref() {
    use verum_vbc::module::ParamDescriptor;

    let mut module = VbcModule::new("live_type_prune".to_string());
    let self_sid = module.intern_string("self");
    let live_tid = add_dummy_type(&mut module, "LiveBox");
    let dead_tid = add_dummy_type(&mut module, "DeadBox");

    // 10 dead nominal types with competing `.compute` and `.deref` methods.
    for i in 0..10 {
        let tid = add_dummy_type(&mut module, &format!("UnusedType{i}"));
        let fid = add_fn(
            &mut module,
            &format!("core.unused.UnusedType{i}.compute"),
            2,
            &[
                Instruction::LoadI { dst: Reg(0), value: i },
                Instruction::Ret { value: Reg(0) },
            ],
        );
        module.functions[fid.0 as usize].parent_type = Some(tid);
        module.functions[fid.0 as usize].params.push(ParamDescriptor {
            name: self_sid,
            type_ref: TypeRef::Concrete(tid),
            ..Default::default()
        });
    }

    // DeadBox.compute + DeadBox.deref must be pruned because DeadBox is never live.
    let dead_compute = add_fn(
        &mut module,
        "app.DeadBox.compute",
        2,
        &[
            Instruction::LoadI { dst: Reg(0), value: -1 },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    module.functions[dead_compute.0 as usize].parent_type = Some(dead_tid);
    module.functions[dead_compute.0 as usize].params.push(ParamDescriptor {
        name: self_sid,
        type_ref: TypeRef::Concrete(dead_tid),
        ..Default::default()
    });
    let dead_deref = add_fn(
        &mut module,
        "app.DeadBox.deref",
        2,
        &[Instruction::Ret { value: Reg(0) }],
    );
    module.functions[dead_deref.0 as usize].parent_type = Some(dead_tid);
    module.functions[dead_deref.0 as usize].params.push(ParamDescriptor {
        name: self_sid,
        type_ref: TypeRef::Concrete(dead_tid),
        ..Default::default()
    });

    // LiveBox.compute + LiveBox.deref must BOTH survive because LiveBox is constructed.
    let live_compute = add_fn(
        &mut module,
        "app.LiveBox.compute",
        2,
        &[
            Instruction::LoadI { dst: Reg(0), value: 77 },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    module.functions[live_compute.0 as usize].parent_type = Some(live_tid);
    module.functions[live_compute.0 as usize].params.push(ParamDescriptor {
        name: self_sid,
        type_ref: TypeRef::Concrete(live_tid),
        ..Default::default()
    });
    let live_deref = add_fn(
        &mut module,
        "app.LiveBox.deref",
        2,
        &[Instruction::Ret { value: Reg(0) }],
    );
    module.functions[live_deref.0 as usize].parent_type = Some(live_tid);
    module.functions[live_deref.0 as usize].params.push(ParamDescriptor {
        name: self_sid,
        type_ref: TypeRef::Concrete(live_tid),
        ..Default::default()
    });

    let compute_sid = module.intern_string("compute");
    add_fn(
        &mut module,
        "main",
        4,
        &[
            Instruction::New {
                dst: Reg(1),
                type_id: live_tid.0,
                field_count: 0,
            },
            Instruction::CallM {
                dst: Reg(0),
                receiver: Reg(1),
                method_id: compute_sid.0,
                args: RegRange {
                    start: Reg(2),
                    count: 0,
                },
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );

    let module = finalize(&module);
    let (mut pruned, stats) =
        prune_for_interpreter_cache_with_stats(&module, 4).expect("should prune dead nominal methods");
    assert_eq!(stats.functions_after, 3, "only main + LiveBox.compute + LiveBox.deref survive");
    assert_eq!(stats.types_after, 1, "only LiveBox survives");
    assert!(pruned.find_function_by_name("app.LiveBox.compute").is_some());
    assert!(pruned.find_function_by_name("app.LiveBox.deref").is_some());
    assert!(pruned.find_function_by_name("app.DeadBox.compute").is_none());
    assert!(pruned.find_function_by_name("app.DeadBox.deref").is_none());

    let bytes = serialize_interpreter_cache(&mut pruned).expect("serialize VEX1");
    let mut image = InterpreterImage::decode_cache(&bytes).expect("strict decode_cache");
    image.prepare_dispatch();
    let main_id = image.module().find_function_by_name("main").unwrap();
    let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
    assert_eq!(vm.execute_function(main_id).unwrap().as_i64(), 77);
}

#[test]
fn open_callm_joins_early_and_late_receivers_by_name_and_arity() {
    use verum_vbc::module::ParamDescriptor;

    fn method(m: &mut VbcModule, owner: &str, argc: usize, result: i64) -> TypeId {
        let tid = add_dummy_type(m, owner);
        let id = add_fn(
            m,
            &format!("app.{owner}.compute"),
            6,
            &[
                Instruction::LoadI { dst: Reg(5), value: result },
                Instruction::Ret { value: Reg(5) },
            ],
        );
        m.functions[id.0 as usize].parent_type = Some(tid);
        for i in 0..=argc {
            let name = m.intern_string(["self", "a", "b", "c", "d"][i]);
            m.functions[id.0 as usize].params.push(ParamDescriptor {
                name,
                type_ref: TypeRef::Concrete(if i == 0 { tid } else { TypeId::INT }),
                ..Default::default()
            });
        }
        tid
    }

    fn execute(mut module: VbcModule) -> i64 {
        let bytes = serialize_interpreter_cache(&mut module).unwrap();
        let mut image = InterpreterImage::decode_cache(&bytes).unwrap();
        image.prepare_dispatch();
        let main = image.module().find_function_by_name("main").unwrap();
        let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
        vm.execute_function(main).unwrap().as_i64()
    }

    let mut m = VbcModule::new("app".to_string());
    let early_zero = method(&mut m, "EarlyZero", 0, 11);
    let early_pair = method(&mut m, "EarlyPair", 2, 12);
    let late_zero = method(&mut m, "LateZero", 0, 13);
    let late_pair = method(&mut m, "LatePair", 2, 73);
    let wrong = method(&mut m, "WrongArity", 4, -1);
    method(&mut m, "Dead", 0, -2);
    let method_id = m.intern_string("compute").0;
    let new = |dst, tid: TypeId| Instruction::New { dst: Reg(dst), type_id: tid.0, field_count: 0 };
    let call = |count| Instruction::CallM {
        dst: Reg(0),
        receiver: Reg(1),
        method_id,
        args: RegRange { start: Reg(3), count },
    };
    let later = add_fn(
        &mut m,
        "later",
        6,
        &[
            new(1, late_pair),
            new(2, late_zero),
            Instruction::LoadI { dst: Reg(3), value: 3 },
            Instruction::LoadI { dst: Reg(4), value: 5 },
            call(2),
            Instruction::Ret { value: Reg(0) },
        ],
    );
    add_fn(
        &mut m,
        "main",
        6,
        &[
            new(1, early_zero),
            new(2, early_pair),
            new(5, wrong),
            call(0),
            Instruction::Call {
                dst: Reg(3),
                func_id: later.0,
                args: RegRange { start: Reg(1), count: 0 },
            },
            Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(0), b: Reg(3) },
            Instruction::Ret { value: Reg(4) },
        ],
    );

    let original = finalize(&m);
    let (pruned, stats) = prune_for_interpreter_cache_with_stats(&original, 1).unwrap();
    assert_eq!(stats.functions_after, 6);
    assert_eq!(stats.types_after, 5);
    // These two conservative edges cannot be observed by executing main alone.
    // EarlyPair predates the two-argument call. LateZero follows the zero-argument call.
    assert!(pruned.find_function_by_name("app.EarlyPair.compute").is_some());
    assert!(pruned.find_function_by_name("app.LateZero.compute").is_some());
    assert!(pruned.find_function_by_name("app.WrongArity.compute").is_none());
    assert!(pruned.find_function_by_name("app.Dead.compute").is_none());
    assert_eq!(execute(original), 84);
    assert_eq!(execute(pruned), 84);
}

#[test]
fn compacts_string_table_and_constant_pool_while_preserving_execution() {
    use verum_vbc::module::Constant;

    let mut module = VbcModule::new("string_const_compact".to_string());
    // Seed 30 dead functions each referencing a unique dead string constant.
    for i in 0..30 {
        let s = module.intern_string(&format!("very_long_dead_stdlib_payload_string_{i:04}"));
        let cid = module.add_constant(Constant::String(s));
        add_fn(
            &mut module,
            &format!("dead_mod.dead_fn_{i}"),
            2,
            &[
                Instruction::LoadK {
                    dst: Reg(0),
                    const_id: cid.0,
                },
                Instruction::Ret { value: Reg(0) },
            ],
        );
    }
    let live_c = module.add_constant(Constant::Int(123456789));
    let live_str = module.intern_string("live_const_str");
    let live_str_c = module.add_constant(Constant::String(live_str));
    add_fn(
        &mut module,
        "main",
        3,
        &[
            Instruction::LoadK {
                dst: Reg(1),
                const_id: live_str_c.0,
            },
            Instruction::LoadK {
                dst: Reg(0),
                const_id: live_c.0,
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );

    let module = finalize(&module);
    let strings_before = module.strings.len();
    let consts_before = module.constants.len();
    let (mut pruned, stats) =
        prune_for_interpreter_cache_with_stats(&module, 4).expect("should prune dead strings & consts");
    assert_eq!(stats.functions_after, 1);
    assert!(
        pruned.strings.len() * 3 < strings_before,
        "expected string pool compaction: {} -> {}",
        strings_before,
        pruned.strings.len()
    );
    assert_eq!(pruned.constants.len(), 2, "only the two live constants survive (was {consts_before})");

    let bytes = serialize_interpreter_cache(&mut pruned).expect("serialize VEX1");
    let mut image = InterpreterImage::decode_cache(&bytes).expect("strict decode_cache");
    image.prepare_dispatch();
    let main_id = image.module().find_function_by_name("main").unwrap();
    let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
    assert_eq!(vm.execute_function(main_id).unwrap().as_i64(), 123456789);
}

#[test]
fn demand_gates_pure_static_ctors_and_retains_live_and_side_effecting_ctors() {
    let mut module = VbcModule::new("ctor_demand".to_string());
    // 10 dead pure static-slot ctors for unread slots 10..20.
    for slot in 10u16..20 {
        let ctor = add_fn(
            &mut module,
            &format!("__tls_init_DEAD_{slot}"),
            2,
            &[
                Instruction::LoadI { dst: Reg(0), value: i64::from(slot) },
                Instruction::ProgramStaticSet { slot, value: Reg(0) },
                Instruction::Ret { value: Reg(0) },
            ],
        );
        module.global_ctors.push((ctor, 0));
    }
    // Live pure static-slot ctor for slot 3 (read by `main`).
    let live_ctor = add_fn(
        &mut module,
        "__tls_init_LIVE_3",
        2,
        &[
            Instruction::LoadI { dst: Reg(0), value: 42 },
            Instruction::ProgramStaticSet { slot: 3, value: Reg(0) },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    module.global_ctors.push((live_ctor, 0));

    // Negative control: side-effecting ctor (user Assert not guarding TypeResource)
    // MUST be retained unconditionally even though its slot 99 is never read.
    let assert_msg = module.intern_string("ctor side-effect check");
    let side_effect_ctor = add_fn(
        &mut module,
        "user_side_effect_ctor",
        2,
        &[
            Instruction::LoadTrue { dst: Reg(0) },
            Instruction::Assert { cond: Reg(0), message_id: assert_msg.0 },
            Instruction::LoadI { dst: Reg(1), value: 99 },
            Instruction::ProgramStaticSet { slot: 99, value: Reg(1) },
            Instruction::Ret { value: Reg(1) },
        ],
    );
    module.global_ctors.push((side_effect_ctor, 0));

    add_fn(
        &mut module,
        "main",
        2,
        &[
            Instruction::ProgramStaticGet { dst: Reg(0), slot: 3 },
            Instruction::Ret { value: Reg(0) },
        ],
    );

    let module = finalize(&module);
    let (mut pruned, stats) =
        prune_for_interpreter_cache_with_stats(&module, 4).expect("should prune unread pure ctors");
    assert_eq!(stats.functions_after, 3, "only main + live_ctor + side_effect_ctor survive");
    assert_eq!(pruned.global_ctors.len(), 2, "live ctor and side-effect ctor stay in global_ctors");
    assert!(pruned.find_function_by_name("__tls_init_LIVE_3").is_some());
    assert!(pruned.find_function_by_name("user_side_effect_ctor").is_some());
    assert!(pruned.find_function_by_name("__tls_init_DEAD_10").is_none());

    let bytes = serialize_interpreter_cache(&mut pruned).expect("serialize VEX1");
    let mut image = InterpreterImage::decode_cache(&bytes).expect("strict decode_cache");
    image.prepare_dispatch();
    let main_id = image.module().find_function_by_name("main").unwrap();
    let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
    vm.run_global_ctors().unwrap();
    assert_eq!(vm.execute_function(main_id).unwrap().as_i64(), 42);
}

#[test]
fn retains_structural_context_only_when_referenced() {
    use verum_ast::{FileId, ItemKind};
    use verum_common::Heap;
    use verum_ast::method_dispatch::MethodDispatch;
    use verum_vbc::types::VariantDescriptor;

    let parsed = verum_fast_parser::FastParser::new()
        .parse_module_str("fn ping() -> Int;", FileId::new(0))
        .expect("parse protocol operation");
    let ItemKind::Function(method) = parsed.items.into_iter().next().unwrap().kind else {
        panic!("expected function declaration");
    };

    let mut module = VbcModule::new("ctx_demand".to_string());
    let mut add_ctx = |name: &str| -> (TypeId, verum_vbc::types::StringId) {
        let id = TypeId(TypeId::FIRST_USER + module.types.len() as u32);
        let name_sid = module.intern_string(name);
        let mut td = TypeDescriptor {
            id,
            name: name_sid,
            kind: TypeKind::Protocol,
            ..Default::default()
        };
        td.variants.push(VariantDescriptor {
            name: module.intern_string(method.name.as_str()),
            method_dispatch: Some(MethodDispatch::from_declaration(&method)),
            payload: Some(TypeRef::Function {
                is_async: false,
                params: Default::default(),
                return_type: Heap::new(TypeRef::Concrete(TypeId::INT)),
                contexts: Default::default(),
            }),
            ..Default::default()
        });
        td.structural_context_methods = Some(std::iter::once(method.clone()).collect());
        module.types.push(td);
        (id, name_sid)
    };
    let (unused_ctx, _) = add_ctx("UnusedCtx");
    let (used_ctx, used_ctx_name) = add_ctx("UsedCtx");

    for i in 0..8 {
        add_fn(
            &mut module,
            &format!("dead_{i}"),
            1,
            &[
                Instruction::LoadI { dst: Reg(0), value: i },
                Instruction::Ret { value: Reg(0) },
            ],
        );
    }
    add_fn(
        &mut module,
        "main",
        2,
        &[
            Instruction::CtxGet {
                dst: Reg(1),
                ctx_type: used_ctx_name.0,
            },
            Instruction::LoadI { dst: Reg(0), value: 7 },
            Instruction::Ret { value: Reg(0) },
        ],
    );

    let module = finalize(&module);
    let (mut pruned, stats) =
        prune_for_interpreter_cache_with_stats(&module, 4).expect("should prune unused structural context");
    assert_eq!(stats.functions_after, 1);
    assert!(pruned.get_type(used_ctx).is_some(), "referenced structural context must survive");
    assert!(pruned.get_type(unused_ctx).is_none(), "unreferenced structural context must be pruned");
    let bytes = serialize_interpreter_cache(&mut pruned).expect("serialize VEX1");
    let decoded = InterpreterImage::decode_cache(&bytes).expect("strict decode_cache");
    assert!(decoded.module().get_type(used_ctx).is_some());
    assert!(decoded.module().get_type(unused_ctx).is_none());
}

// StringIds are byte offsets. "junk" and "main" have the same length, so
// the old offset for "hidden" still denotes a *valid* string ("shared")
// after compaction. A bounds check alone cannot establish this binding.
fn dependency_program() -> VbcModule {
    use verum_vbc::module::{Constant, ModuleDependency};
    let mut module = VbcModule::new("dependency_projection".into());
    module.intern_string("junk");
    let hidden = module.intern_string("hidden");
    let shared = module.intern_string("shared");
    module.dependencies.extend([
        ModuleDependency {
            name: hidden,
            hash: 37,
        },
        ModuleDependency {
            name: shared,
            hash: 91,
        },
    ]);
    let literal = module.add_constant(Constant::String(shared));
    add_fn(
        &mut module,
        "main",
        2,
        &[
            Instruction::LoadK {
                dst: Reg(1),
                const_id: literal.0,
            },
            Instruction::LoadI {
                dst: Reg(0),
                value: 17,
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    for i in 0..verum_vbc::cache_prune::DEFAULT_MIN_PRUNE_FUNCTIONS {
        add_fn(
            &mut module,
            &format!("unused_{i}"),
            1,
            &[
                Instruction::LoadI {
                    dst: Reg(0),
                    value: 0,
                },
                Instruction::Ret { value: Reg(0) },
            ],
        );
    }
    // Exercise the ordinary wire reader that supplies module.dependencies.
    finalize(&module)
}

#[test]
fn cache_keeps_the_full_image_for_unrelocated_execution_metadata() {
    use verum_vbc::metadata::{
        device::ValueId,
        distribution::CollectiveOp,
        shape::{DType, InstructionId, StaticShape},
    };

    // Function 1 disappears during ordinary pruning. Its derivative marker
    // must never become dangling, even if all the bytecode itself validates.
    let original = dependency_program();
    assert_eq!(
        prune_for_interpreter_cache_with_stats(&original, 4).unwrap().1.functions_after,
        1,
    );
    for section in ["autodiff", "shape", "mlir", "device", "distribution"] {
        let mut input = original.clone();
        match section {
            "autodiff" => input.autodiff_graph.differentiable_functions.push(FunctionId(1)),
            "shape" => input.shape_metadata.add_static_shape(
                InstructionId(0),
                StaticShape::from_static(&[4], DType::F32),
            ),
            "mlir" => input.mlir_hints.mark_lowerable(InstructionId(0)),
            "device" => input.device_hints.pinned_allocations.push(ValueId(0)),
            "distribution" => input.distribution.add_collective(CollectiveOp::broadcast(ValueId(0))),
            _ => unreachable!(),
        }
        let bytes = serialize_module(&input).unwrap();
        assert!(prune_for_interpreter_cache_with_stats(&input, 4).is_none(), "{section}");
        assert_eq!(serialize_module(&input).unwrap(), bytes, "{section}");

        let expected = serialize_interpreter_cache(&mut input.clone()).unwrap();
        let actual = verum_vbc::serialize::serialize_pruned_interpreter_cache(&mut input).unwrap();
        assert_eq!(actual, expected, "{section}");
        let image = InterpreterImage::decode_cache(&actual).unwrap();
        assert_eq!(image.module().functions.len(), original.functions.len());
        if section == "autodiff" {
            assert_eq!(image.module().autodiff_graph.differentiable_functions, [FunctionId(1)]);
        }
    }
}

#[test]
fn direct_assembly_relocates_metadata_without_changing_the_source_image() {
    use verum_vbc::{
        module::{SourceMap, SourceMapEntry},
        typed_facts::TypedExecutionFacts,
    };
    let mut source = dependency_program();
    source.source_dir = Some("source-root".into());
    source.field_id_to_name.push("sample".into());
    let path = source.intern_string("sample.vr");
    let live = SourceMapEntry {
        bytecode_offset: source.functions[0].bytecode_offset,
        file_idx: 0,
        line: 12,
        column: 3,
    };
    let dead = SourceMapEntry {
        bytecode_offset: source.functions[1].bytecode_offset,
        line: 27,
        ..live
    };
    source.source_map = Some(SourceMap {
        files: vec![path],
        entries: vec![live, dead],
    });
    source.typed_facts = TypedExecutionFacts::derive_for_module(&source);
    let original = serialize_module(&source).unwrap();
    let (mut image, stats) = prune_for_interpreter_cache_with_stats(&source, 4).unwrap();
    assert_eq!(stats.functions_after, 1);
    assert_eq!(image.source_dir, source.source_dir);
    assert_eq!(image.field_id_to_name, source.field_id_to_name);
    assert_eq!(image.name, source.name);
    assert!(image.typed_facts.get(FunctionId(0)).is_some());
    assert!(image.typed_facts.get(FunctionId(1)).is_none());
    let map = image.source_map.as_ref().unwrap();
    assert_eq!(map.entries.as_slice(), &[live]);
    assert_eq!(image.get_string(map.files[0]), Some("sample.vr"));
    assert_ne!(path, map.files[0]);
    assert_eq!(source.source_map.as_ref().unwrap().entries.as_slice(), &[live, dead]);
    assert_eq!(serialize_module(&source).unwrap(), original);

    let bytes = serialize_interpreter_cache(&mut image).unwrap();
    let mut decoded = InterpreterImage::decode_cache(&bytes).unwrap();
    decoded.prepare_dispatch();
    let mut vm = decoded.instantiate(InterpreterConfig::default()).unwrap();
    assert_eq!(vm.execute_function(FunctionId(0)).unwrap().as_i64(), 17);
}

#[test]
fn dependency_names_survive_a_valid_but_unrelated_old_offset() {
    use verum_vbc::serialize::serialize_pruned_interpreter_cache;
    let mut module = dependency_program();
    let check = |image: &VbcModule| {
        assert_eq!(image.dependencies.len(), 2);
        for (dep, (name, hash)) in image
            .dependencies
            .iter()
            .zip([("hidden", 37), ("shared", 91)])
        {
            assert_eq!(image.get_string(dep.name), Some(name));
            assert_eq!(dep.hash, hash);
        }
    };
    check(&module);
    let old = module.dependencies[0].name;
    let (pruned, stats) = prune_for_interpreter_cache_with_stats(&module, 4).unwrap();
    assert_eq!(stats.functions_after, 1);
    assert_eq!(pruned.get_string(old), Some("shared"));
    check(&pruned);
    check(&module);
    let bytes = serialize_pruned_interpreter_cache(&mut module).unwrap();
    let mut image = InterpreterImage::decode_cache(&bytes).unwrap();
    assert_eq!(
        image.module().functions.len(),
        1,
        "unexpected full-image fallback"
    );
    check(image.module());
    assert_eq!(
        image.module().header.dependency_hash,
        module.header.dependency_hash
    );
    image.prepare_dispatch();
    let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
    assert_eq!(vm.execute_function(FunctionId(0)).unwrap().as_i64(), 17);
}

#[test]
fn dependency_names_reject_an_invalid_input_offset_even_on_cache_fallback() {
    use verum_vbc::{VbcError, serialize::serialize_pruned_interpreter_cache, types::StringId};
    let mut source = dependency_program();
    source.dependencies[0].name = StringId(u32::MAX);
    assert!(prune_for_interpreter_cache_with_stats(&source, 4).is_none());
    assert!(matches!(
        serialize_pruned_interpreter_cache(&mut source),
        Err(VbcError::InvalidStringId(u32::MAX))
    ));
    assert_eq!(source.dependencies[0].name, StringId(u32::MAX));
}

#[test]
fn compacted_body_seals_reuse_only_exact_verified_bytes() {
    use verum_common::{
        List,
        value_use::{BindingId, ValueUseEvent, ValueUseId, ValueUseOperation, ValueUseSite},
    };
    use verum_vbc::{
        typed_facts::{TypedExecutionFacts, TypedFactsError},
        value_use::{ValueUsePlan, ValueUseReceipt},
    };

    let mut source = VbcModule::new("seals".into());
    let leaf = [
        Instruction::LoadI {
            dst: Reg(0),
            value: 17,
        },
        Instruction::Ret { value: Reg(0) },
    ];
    add_fn(&mut source, "unused0", 1, &leaf);
    add_fn(&mut source, "unused1", 1, &leaf);
    let helper = add_fn(&mut source, "helper", 1, &leaf);
    let caller = [
        Instruction::Call {
            dst: Reg(0),
            func_id: helper.0,
            args: RegRange::new(Reg(0), 0),
        },
        Instruction::Ret { value: Reg(0) },
    ];
    let main = add_fn(&mut source, "main", 1, &caller);
    let mut source = finalize(&source);
    for (id, ops) in [(helper, &leaf), (main, &caller)] {
        let mut uses = List::new();
        uses.push(ValueUseReceipt {
            event: ValueUseEvent {
                id: ValueUseId(0),
                binding: BindingId(0),
                destination: None,
                site: ValueUseSite::Return,
                operation: ValueUseOperation::Unknown,
            },
            instruction: 1,
            operand: Reg(0),
            declaration_type: None,
        });
        let desc = &mut source.functions[id.0 as usize];
        desc.value_uses = ValueUsePlan::new(ops, uses, desc);
        assert!(source.value_use_receipts(id).is_some());
    }
    source.typed_facts = TypedExecutionFacts::derive_for_module(&source);
    let before = serialize_module(&source).unwrap();
    let (pruned, _) = prune_for_interpreter_cache_with_stats(&source, 4).unwrap();
    assert_eq!(serialize_module(&source).unwrap(), before);
    pruned.typed_facts.verify_against(&pruned).unwrap();
    for (old, new) in [(helper, FunctionId(0)), (main, FunctionId(1))] {
        let old_digest = source.typed_facts.get(old).unwrap().bytecode_digest;
        let new_digest = pruned.typed_facts.get(new).unwrap().bytecode_digest;
        // The helper moves without a byte change. The Call target 2 becomes 0.
        assert_eq!(old_digest == new_digest, old == helper);
        assert_eq!(
            pruned.value_use_receipts(new),
            source.value_use_receipts(old)
        );
    }

    // Neither the destination stamp nor a still-current companion seal
    // can repair a stale source receipt.
    for with_facts in [true, false] {
        let mut stale = source.clone();
        if !with_facts {
            stale.typed_facts = TypedExecutionFacts::new();
            let (only_plans, _) = prune_for_interpreter_cache_with_stats(&stale, 4).unwrap();
            assert!(only_plans.typed_facts.is_empty());
            assert!(only_plans.value_use_receipts(FunctionId(1)).is_some());
        }
        stale.functions[main.0 as usize]
            .value_uses
            .as_mut()
            .unwrap()
            .body_hash[0] ^= 1;
        assert!(stale.value_use_receipts(main).is_none());
        assert!(prune_for_interpreter_cache_with_stats(&stale, 4).is_none());
    }
    // Verify the original facts even for functions about to disappear.
    let mut stale = source;
    let offset = stale.functions[0].bytecode_offset as usize;
    stale.bytecode[offset] ^= 1;
    assert!(matches!(
        stale.typed_facts.verify_against(&stale),
        Err(TypedFactsError::BytecodeDigestMismatch(FunctionId(0)))
    ));
    assert!(prune_for_interpreter_cache_with_stats(&stale, 4).is_none());
}

#[test]
fn cache_writer_rechecks_a_projection_after_public_mutation() {
    use verum_vbc::{
        VbcError, module::CallableDeclarationIdentity,
        serialize::serialize_pruned_interpreter_cache,
    };

    let mut source = dependency_program();
    let (mut exposed, _) = prune_for_interpreter_cache_with_stats(&source, 4).unwrap();
    let reference = serialize_interpreter_cache(&mut exposed).unwrap();
    let bytes = serialize_pruned_interpreter_cache(&mut source).unwrap();
    assert_eq!(bytes, reference);
    assert_eq!(
        InterpreterImage::decode_cache(&bytes)
            .unwrap()
            .module()
            .functions
            .len(),
        1
    );

    // The same inconsistency must fail both during pruning and after
    // ownership has escaped through the public, mutable module API.
    for module in [&mut source, &mut exposed] {
        let source_name = module.functions[0].name;
        module.functions[0].declaration_identity = Some(CallableDeclarationIdentity {
            source_name,
            lexical_parent: None,
        });
        assert!(prune_for_interpreter_cache_with_stats(module, 4).is_none());
        assert!(matches!(
            serialize_pruned_interpreter_cache(module),
            Err(VbcError::Serialization(message)) if message.contains("has no source signature")
        ));
        module.functions[0].declaration_identity = None;
    }

    exposed
        .declaration_type_bindings
        .insert(Default::default(), Default::default());
    assert!(matches!(
        serialize_interpreter_cache(&mut exposed),
        Err(VbcError::Serialization(message)) if message.contains("empty declaration owner")
    ));
}

#[test]
fn pruning_cannot_disambiguate_a_symbolic_generic_call_by_dropping_a_candidate() {
    use verum_vbc::{
        cache_prune::DEFAULT_MIN_PRUNE_FUNCTIONS,
        module::XMOD_CALL_ID_BAND_BASE as BAND,
        serialize::serialize_pruned_interpreter_cache,
        types::{TypeParamDescriptor, TypeParamId},
    };

    let mut source = VbcModule::new("bands".into());
    let body = |value| {
        [
            Instruction::LoadI { dst: Reg(0), value },
            Instruction::Ret { value: Reg(0) },
        ]
    };
    for i in 0..DEFAULT_MIN_PRUNE_FUNCTIONS {
        add_fn(&mut source, &format!("dead_{i}"), 1, &body(0));
    }
    let provider = add_fn(&mut source, "lib.choose", 1, &body(42));
    let symbol = source.intern_string("lib.choose");
    source
        .external_function_names
        .push((FunctionId(BAND), symbol));
    let names = [source.intern_string("U"), source.intern_string("T")];
    let desc = &mut source.functions[provider.0 as usize];
    desc.is_generic = true;
    for (id, name) in [(1, names[0]), (0, names[1])] {
        desc.type_params.push(TypeParamDescriptor {
            id: TypeParamId(id),
            name,
            ..Default::default()
        });
    }
    add_fn(
        &mut source,
        "main",
        1,
        &[
            Instruction::CallG {
                dst: Reg(0),
                func_id: BAND,
                type_args: vec![
                    TypeRef::Concrete(TypeId::INT),
                    TypeRef::Concrete(TypeId::BOOL),
                ],
                args: RegRange::new(Reg(0), 0),
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    source.update_flags();
    assert!(source.resolve_external_bands().is_empty());

    let prior = serialize_interpreter_cache(&mut source.clone()).unwrap();
    let full = InterpreterImage::decode_cache(&prior).unwrap();
    assert_eq!(full.module().resolve_band_id(BAND), Some(provider));
    let wire = serialize_pruned_interpreter_cache(&mut source).unwrap();
    let compact = InterpreterImage::decode_cache(&wire).unwrap();
    let projected = compact.module();
    assert_eq!(projected.resolve_band_id(BAND), Some(FunctionId(0)));
    for (slot, (id, spelling)) in [(1, "U"), (0, "T")].into_iter().enumerate() {
        let parameter = &projected.functions[0].type_params[slot];
        assert_eq!(parameter.id, TypeParamId(id));
        assert_eq!(projected.get_string(parameter.name), Some(spelling));
    }

    // An unpopulated loader cache is harmless. An inconsistent, populated
    // entry must not select a different slot for the reachability walk.
    let mut uncached = source.clone();
    uncached.resolved_band_map.clear();
    let (rebuilt, _) = prune_for_interpreter_cache_with_stats(&uncached, 4).unwrap();
    assert_eq!(rebuilt.resolve_band_id(BAND), Some(FunctionId(0)));
    uncached.resolved_band_map.insert(BAND, FunctionId(0));
    assert!(prune_for_interpreter_cache_with_stats(&uncached, 4).is_none());

    // A ranked fallback can find a body under a shorter name. It cannot
    // supply the declaration required for a direct symbolic CallG.
    let mut imported = source.clone();
    let alias = imported.intern_string("core.lib.choose");
    imported.external_function_names[0].1 = alias;
    assert!(!imported.resolve_external_bands().is_empty());
    assert_eq!(
        imported.resolve_carried_call("core.lib.choose"),
        Some(provider)
    );
    assert!(prune_for_interpreter_cache_with_stats(&imported, 4).is_none());
    let expected = serialize_interpreter_cache(&mut imported.clone()).unwrap();
    let fallback = serialize_pruned_interpreter_cache(&mut imported).unwrap();
    assert_eq!(fallback, expected);
    assert!(InterpreterImage::decode_cache(&fallback).is_err());

    // A second definition leaves the band unresolved. Ranked lookup
    // would keep only the first, after which the projected table would
    // misleadingly report a unique target.
    add_fn(&mut source, "lib.choose", 1, &body(99));
    assert!(!source.resolve_external_bands().is_empty());
    assert_eq!(source.resolve_band_id(BAND), None);
    let expected = serialize_interpreter_cache(&mut source.clone()).unwrap();
    use verum_vbc::VbcError;
    match InterpreterImage::decode_cache(&expected) {
        Err(VbcError::InvalidFunctionId(BAND)) => {}
        Err(VbcError::MultipleErrors(errors)) => {
            assert!(
                errors
                    .iter()
                    .any(|e| matches!(e, VbcError::InvalidFunctionId(BAND)))
            );
        }
        _ => panic!("the full image must reject the ambiguous band"),
    }
    assert!(prune_for_interpreter_cache_with_stats(&source, 4).is_none());
    let fallback = serialize_pruned_interpreter_cache(&mut source).unwrap();
    assert_eq!(fallback, expected);
    assert!(InterpreterImage::decode_cache(&fallback).is_err());
}

#[test]
fn prunes_dead_blanket_implementations_and_unrelated_types_while_keeping_live_ones() {
    use verum_ast::source_implementation::AssociatedImplementationSource;
    use verum_fast_parser::Parser;
    use verum_vbc::types::{ImplementationApplication, ProtocolId, ProtocolImpl};

    let mut module = VbcModule::new("blanket_prune_test".to_string());
    for i in 0..10 {
        add_fn(
            &mut module,
            &format!("dead_pad_{i}"),
            1,
            &[
                Instruction::LoadI { dst: Reg(0), value: i },
                Instruction::Ret { value: Reg(0) },
            ],
        );
    }

    // Parse a protocol declaration + two unconstrained blanket impl sources so
    // `source_declaration_integrity` validates both blanket rows cleanly.
    let src = r#"
type Convert<U> is protocol {
    fn convert(&self) -> U;
};
implement<T> Convert<DeadTarget> for T {
    fn convert(&self) -> DeadTarget { panic("unused") }
}
implement<T> Convert<LiveTarget> for T {
    fn convert(&self) -> LiveTarget { panic("used") }
}
"#;
    let ast = Parser::new(src).parse_module().expect("parse blanket test");
    let proto_decl = match &ast.items[0].kind {
        verum_ast::ItemKind::Type(t) => t.clone(),
        _ => panic!("expected type decl"),
    };
    let dead_impl_source = match &ast.items[1].kind {
        verum_ast::ItemKind::Impl(i) => {
            AssociatedImplementationSource::new("blanket_prune_test".into(), i).expect("dead impl")
        }
        _ => panic!("expected impl decl"),
    };
    let live_impl_source = match &ast.items[2].kind {
        verum_ast::ItemKind::Impl(i) => {
            AssociatedImplementationSource::new("blanket_prune_test".into(), i).expect("live impl")
        }
        _ => panic!("expected impl decl"),
    };

    let dead_target_tid = add_dummy_type(&mut module, "DeadTarget");
    let live_target_tid = add_dummy_type(&mut module, "LiveTarget");
    let dead_method = add_fn(
        &mut module,
        "Convert.dead_convert",
        1,
        &[
            Instruction::LoadI { dst: Reg(0), value: 1 },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    let live_method = add_fn(
        &mut module,
        "Convert.live_convert",
        1,
        &[
            Instruction::LoadI { dst: Reg(0), value: 42 },
            Instruction::Ret { value: Reg(0) },
        ],
    );

    let proto_tid = TypeId(TypeId::FIRST_USER + module.types.len() as u32);
    let mut proto_td = TypeDescriptor::default();
    proto_td.id = proto_tid;
    proto_td.name = module.intern_string("Convert");
    proto_td.kind = TypeKind::Protocol;
    proto_td.resource_discipline = proto_decl.resource_discipline();
    proto_td.source_declaration = Some(proto_decl);
    proto_td.type_params.push(verum_vbc::types::TypeParamDescriptor {
        id: verum_vbc::types::TypeParamId(0),
        name: module.intern_string("U"),
        ..Default::default()
    });
    let method_var = verum_vbc::types::VariantDescriptor {
        name: module.intern_string("convert"),
        tag: 0,
        kind: verum_vbc::types::VariantKind::Unit,
        payload: Some(TypeRef::Function {
            params: Vec::new(),
            return_type: Box::new(TypeRef::Generic(verum_vbc::types::TypeParamId(0))),
            contexts: Default::default(),
            is_async: false,
        }),
        ..Default::default()
    };
    proto_td.variants.push(method_var);
    proto_td.blanket_implementations.push(ProtocolImpl {
        source_implementation: Some(dead_impl_source),
        protocol: ProtocolId(proto_tid.0),
        methods: vec![dead_method.0],
        associated_types: Vec::new(),
        application: Some(ImplementationApplication {
            scope: [1u8; 32],
            arguments: vec![TypeRef::Concrete(dead_target_tid)],
        }),
        protocol_args_text: Vec::new(),
        type_param_fn_bounds: Vec::new(),
    });
    proto_td.blanket_implementations.push(ProtocolImpl {
        source_implementation: Some(live_impl_source),
        protocol: ProtocolId(proto_tid.0),
        methods: vec![live_method.0],
        associated_types: Vec::new(),
        application: Some(ImplementationApplication {
            scope: [2u8; 32],
            arguments: vec![TypeRef::Concrete(live_target_tid)],
        }),
        protocol_args_text: Vec::new(),
        type_param_fn_bounds: Vec::new(),
    });
    module.types.push(proto_td);

    // `main` references `Convert` (keeping the protocol live) and calls ONLY
    // `live_method` (leaving `dead_method` and `DeadTarget` unreachable).
    add_fn(
        &mut module,
        "main",
        2,
        &[
            Instruction::LoadT {
                dst: Reg(1),
                type_ref: TypeRef::Concrete(proto_tid),
            },
            Instruction::Call {
                dst: Reg(0),
                func_id: live_method.0,
                args: RegRange::new(Reg(0), 0),
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );

    let full = finalize(&module);
    let (pruned, _) = prune_for_interpreter_cache_with_stats(&full, 4)
        .expect("module with dead blanket impl should prune cleanly");

    let proto = pruned
        .types
        .iter()
        .find(|t| t.id == proto_tid)
        .expect("live protocol descriptor must survive");
    assert_eq!(
        proto.blanket_implementations.len(),
        1,
        "dead blanket implementation row must be dropped while live row survives"
    );
    assert!(
        pruned.types.iter().any(|t| t.id == live_target_tid),
        "type referenced by surviving blanket implementation must remain live"
    );
    assert!(
        !pruned.types.iter().any(|t| t.id == dead_target_tid),
        "type referenced only by dead blanket implementation must be pruned"
    );
}
