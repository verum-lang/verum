//! A field transfer at construction and retirement in a different frame
//! are independent. In particular, a successfully moved field can escape
//! through the caller even when its producer has no surviving references.
use verum_common::{List, Maybe};
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{CompareOp, RegRange, UnaryIntOp},
    interpreter::{Interpreter, InterpreterConfig, InterpreterImage, OBJECT_HEADER_SIZE},
    module::ParamDescriptor,
    serialize::serialize_module,
    types::{CbgrTier, FieldDescriptor, Mutability, TypeDescriptor, TypeKind},
};

const ENTRY: FunctionId = FunctionId(0);
const PACKET: TypeId = TypeId(TypeId::FIRST_USER);
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);
const OWNER: TypeRef = TypeRef::Concrete(PACKET);
const OUTPUT: Reg = Reg(1);
const BINDING: Reg = Reg(2);
const TEMP: Reg = Reg(3);
const ARG: Reg = Reg(4);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Use {
    Drop,
    PriorReceiver(Reg),
    Read,
    NumericSelf(Maybe<Mutability>),
    Alias,
    ExportField,
}

fn append(module: &mut VbcModule, mut f: FunctionDescriptor, ops: &[I]) {
    f.id = FunctionId(module.functions.len() as u32);
    f.bytecode_offset = module.bytecode.len() as u32;
    encode_instructions_with_fixup(ops, &mut module.bytecode);
    f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
    module.add_function(f);
}

fn producer_body(module: &mut VbcModule, fields: usize) -> List<I> {
    let mut packet = TypeDescriptor {
        id: PACKET,
        name: module.intern_string("Packet"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    let mut ops = List::new();
    let mut install = List::new();
    let mut drops = List::new();
    let buffers = [("left", Reg(6), Reg(7), 17), ("right", Reg(1), Reg(5), 49)];
    for (i, &(name, list, local, len)) in buffers[..fields].iter().enumerate() {
        let ty = TypeRef::Array {
            element: Box::new(INT),
            length: len,
        };
        packet.fields.push(FieldDescriptor {
            name: module.intern_string(name),
            type_ref: ty.clone(),
            declaration_type: Some(ty.clone()),
            offset: (i * size_of::<Value>()) as u32,
            ..Default::default()
        });
        // Grow independently so the two backing allocations have different
        // sizes, contents and replacement histories.
        ops.extend([
            I::LoadI {
                dst: Reg(0),
                value: len as i64,
            },
            I::NewList {
                dst: list,
                capacity_hint: 0,
            },
            I::LoadI {
                dst: Reg(4),
                value: 73 + i as i64,
            },
            I::Mov {
                dst: Reg(2),
                src: Reg(4),
            },
            I::LoadI {
                dst: Reg(3),
                value: 0,
            },
            I::CmpI {
                op: CompareOp::Lt,
                dst: Reg(4),
                a: Reg(3),
                b: Reg(0),
            },
            I::JmpNot {
                cond: Reg(4),
                offset: 5,
            },
            I::CloneTyped {
                dst: Reg(4),
                src: Reg(2),
                type_ref: INT,
            },
            I::ListPush { list, val: Reg(4) },
            I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(3),
                src: Reg(3),
            },
            I::Jmp { offset: -5 },
            I::Mov {
                dst: local,
                src: list,
            },
        ]);
        install.extend([
            I::CloneTyped {
                dst: Reg(4),
                src: local,
                type_ref: ty.clone(),
            },
            I::SetF {
                obj: Reg(3),
                field_idx: i as u32,
                value: Reg(4),
            },
        ]);
        drops.push(I::DropTyped {
            src: local,
            type_ref: ty,
        });
    }
    module.types.push(packet);
    module.header.type_table_count = module.types.len() as u32;
    ops.push(I::New {
        dst: Reg(3),
        type_id: PACKET.0,
        field_count: fields as u32,
    });
    ops.extend(install);
    ops.push(I::Mov {
        dst: Reg(4),
        src: Reg(3),
    });
    ops.extend(drops);
    ops.push(I::Ret { value: Reg(4) });
    ops
}

fn producer(module: &mut VbcModule, fields: usize) {
    let ops = producer_body(module, fields);
    let mut f = FunctionDescriptor::new(module.intern_string("fresh"));
    f.register_count = 8;
    f.return_type = OWNER;
    append(module, f, &ops);
}

fn fixture(fields: usize, usage: Use) -> [Interpreter; 2] {
    let mut module = VbcModule::new("returned_record".into());
    let mut caller = FunctionDescriptor::new(module.intern_string("consume"));
    caller.return_type = INT;
    caller.register_count = 6;
    let mut ops = List::new();
    if let Use::PriorReceiver(slot) = usage {
        caller.register_count = 74;
        // A borrowed and a by-value call precede the producer. The latter
        // makes OUTPUT a potential implicit receiver, never a real loan.
        for (receiver, name) in [(slot, "Int.prior_loan"), (OUTPUT, "Int.prior_value")] {
            ops.extend([
                I::LoadI {
                    dst: receiver,
                    value: 1,
                },
                I::CallM {
                    dst: TEMP,
                    receiver,
                    method_id: module.intern_string(name).0,
                    args: RegRange::default(),
                },
            ]);
        }
    }
    ops.extend([
        I::Call {
            dst: OUTPUT,
            func_id: 1,
            args: RegRange::default(),
        },
        I::Mov {
            dst: BINDING,
            src: OUTPUT,
        },
    ]);
    let last = (fields - 1) as u32;
    let index = if fields == 1 { 16 } else { 48 };
    match usage {
        Use::Drop | Use::PriorReceiver(_) => ops.push(I::LoadI {
            dst: TEMP,
            value: 0,
        }),
        Use::Alias => ops.extend([
            I::Mov {
                dst: ARG,
                src: BINDING,
            },
            I::GetF {
                dst: TEMP,
                obj: ARG,
                field_idx: last,
            },
        ]),
        Use::Read | Use::NumericSelf(_) | Use::ExportField => ops.extend([
            I::Ref {
                dst: TEMP,
                src: BINDING,
            },
            I::Mov {
                dst: ARG,
                src: TEMP,
            },
            I::Call {
                dst: TEMP,
                func_id: 2,
                args: RegRange::new(ARG, 1),
            },
        ]),
    }
    ops.extend([
        I::DropTyped {
            src: BINDING,
            type_ref: OWNER,
        },
        I::LoadUnit { dst: BINDING },
    ]);
    if matches!(usage, Use::Alias | Use::ExportField) {
        // The record itself is gone. Its exported field must still work.
        ops.extend([
            I::LoadI {
                dst: Reg(5),
                value: index,
            },
            I::GetE {
                dst: TEMP,
                arr: TEMP,
                idx: Reg(5),
            },
        ]);
    }
    ops.push(I::Ret { value: TEMP });
    append(&mut module, caller, &ops);
    producer(&mut module, fields);
    if matches!(usage, Use::Read | Use::NumericSelf(_) | Use::ExportField) {
        let mut f = FunctionDescriptor::new(module.intern_string("read"));
        f.register_count = 4;
        f.params.push(ParamDescriptor {
            name: module.intern_string("packet"),
            type_ref: TypeRef::reference(OWNER, Mutability::Immutable, CbgrTier::Tier0),
            ..Default::default()
        });
        let mut body = List::new();
        if let Use::NumericSelf(_) = usage {
            // This numeric slot becomes the projected field immediately
            // after dispatch. The index depends on the selected method.
            body.extend([
                I::LoadI {
                    dst: Reg(1),
                    value: 100,
                },
                I::CallM {
                    dst: Reg(2),
                    receiver: Reg(1),
                    method_id: module.intern_string("Int.record_index").0,
                    args: RegRange::default(),
                },
            ]);
        }
        body.push(I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: last,
        });
        if usage == Use::Read {
            body.push(I::LoadI {
                dst: Reg(2),
                value: index,
            });
        }
        if usage != Use::ExportField {
            f.return_type = INT;
            body.extend([
                I::GetE {
                    dst: Reg(3),
                    arr: Reg(1),
                    idx: Reg(2),
                },
                I::Ret { value: Reg(3) },
            ]);
        } else {
            f.return_type = TypeRef::Array {
                element: Box::new(INT),
                length: (index + 1) as u64,
            };
            body.push(I::Ret { value: Reg(1) });
        }
        append(&mut module, f, &body);
    }
    if let Use::PriorReceiver(_) = usage {
        for (name, ty) in [
            (
                "Int.prior_loan",
                TypeRef::reference(INT, Mutability::Immutable, CbgrTier::Tier0),
            ),
            ("Int.prior_value", INT),
        ] {
            let mut method = FunctionDescriptor::new(module.intern_string(name));
            method.register_count = 2;
            method.has_source_body = true;
            method.return_type = INT;
            method.params.push(ParamDescriptor {
                name: module.intern_string("self"),
                type_ref: ty,
                ..Default::default()
            });
            append(
                &mut module,
                method,
                &[
                    I::LoadI {
                        dst: Reg(1),
                        value: 0,
                    },
                    I::Ret { value: Reg(1) },
                ],
            );
        }
    }
    if let Use::NumericSelf(borrow) = usage {
        let mut method = FunctionDescriptor::new(module.intern_string("Int.record_index"));
        method.register_count = 2;
        method.has_source_body = true;
        method.return_type = INT;
        method.params.push(ParamDescriptor {
            name: module.intern_string("self"),
            type_ref: borrow.map_or(INT, |mode| TypeRef::reference(INT, mode, CbgrTier::Tier0)),
            ..Default::default()
        });
        append(
            &mut module,
            method,
            &[
                I::LoadI {
                    dst: Reg(1),
                    value: index,
                },
                I::Ret { value: Reg(1) },
            ],
        );
    }
    module.header.function_table_count = module.functions.len() as u32;
    let wire = serialize_module(&module).unwrap();
    [
        InterpreterImage::from_linked(module.into()).unwrap(),
        InterpreterImage::decode(&wire).unwrap(),
    ]
    .map(|image| image.instantiate(InterpreterConfig::default()).unwrap())
}

fn check(usage: Use, retained: bool) {
    for fields in [1usize, 2] {
        for mut vm in fixture(fields, usage) {
            let expected = if matches!(usage, Use::Drop | Use::PriorReceiver(_)) {
                0
            } else {
                72 + fields as i64
            };
            // Populate the verified direct-call sites before testing reuse.
            assert_eq!(
                vm.execute_function(ENTRY).unwrap().try_as_i64(),
                Some(expected)
            );
            let before = vm.state.heap.stats().clone();
            let live = vm.state.heap.allocated();
            assert_eq!(
                vm.execute_function(ENTRY).unwrap().try_as_i64(),
                Some(expected)
            );
            let heap = &vm.state.heap;
            let after = heap.stats();
            let allocations = if fields == 1 { 6 } else { 12 };
            let pairs = 2 * fields as u64;
            // The second producer fills 49 slots and avoids the intermediate
            // 32-slot buffer independently of the two array transfers.
            let skipped_growth = u64::from(fields == 2);
            assert_eq!(
                after.total_allocs - before.total_allocs,
                allocations,
                "{usage:?}"
            );
            assert_eq!(
                after.elided_allocs - before.elided_allocs,
                pairs + skipped_growth,
                "{usage:?}"
            );
            assert_eq!(
                after.total_frees - before.total_frees,
                allocations - if retained { pairs } else { 0 },
                "{usage:?}"
            );
            let bytes = [32, 64][..fields]
                .iter()
                .map(|&cap| 2 * OBJECT_HEADER_SIZE + (3 + cap) * size_of::<Value>())
                .sum::<usize>();
            assert_eq!(
                heap.allocated() - live,
                if retained { bytes } else { 0 },
                "{usage:?}"
            );
        }
    }
}

#[test]
fn returned_fields_require_the_actual_history_of_the_callers_output_slot() {
    // These slots share the compact frame bit across distinct root words.
    check(Use::PriorReceiver(Reg(73)), false);
    check(Use::PriorReceiver(OUTPUT), true);
}

#[test]
fn a_transferred_record_retires_each_field_at_its_callers_drop() {
    check(Use::Drop, false);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Collision {
    Array,
    Transfer,
}

fn check_collision(site: Collision) {
    use verum_vbc::bytecode::decode_instruction;

    let mut module = VbcModule::new("colliding_arrays".into());
    let body = producer_body(&mut module, 2);
    let after_site = |bytes: &[u8]| {
        let mut pc = 0;
        loop {
            let op = decode_instruction(bytes, &mut pc).unwrap();
            if matches!(
                (site, op),
                (Collision::Array, I::ListPush { .. }) | (Collision::Transfer, I::New { .. })
            ) {
                return pc;
            }
        }
    };
    let mut encoded = Default::default();
    encode_instructions_with_fixup(&body, &mut encoded);
    let original = after_site(&encoded);
    let (bucket, slots) = match site {
        Collision::Array => (96, 256),
        Collision::Transfer => (0, 64),
    };
    for (id, name) in ["first", "aliased", "last"].into_iter().enumerate() {
        // The first constructor in all three functions occupied the same
        // direct-mapped slot, even though the function and wire PC differ.
        let target = match site {
            Collision::Array => 96 ^ (id * 31),
            Collision::Transfer => 192 ^ (id * 31),
        };
        let mut ops = List::new();
        if site == Collision::Array {
            ops.extend(std::iter::repeat_n(I::Nop, target - original));
        }
        for op in &body {
            if matches!(op, I::New { .. }) {
                if site == Collision::Transfer {
                    // Both ListPush PCs stay unchanged. Only the New sites
                    // collide, isolating the second proof cache.
                    ops.extend(std::iter::repeat_n(I::Nop, target - original));
                } else if id == 1 {
                    // This producer cannot retire the first array.
                    ops.push(I::Mov {
                        dst: Reg(8),
                        src: Reg(6),
                    });
                }
            }
            ops.push(op.clone());
            if site == Collision::Transfer && id == 1 && matches!(op, I::SetF { field_idx: 0, .. })
            {
                // An alias of a partially initialized record prevents the
                // transfer, but both source arrays are still private.
                ops.push(I::Mov {
                    dst: Reg(8),
                    src: Reg(3),
                });
            }
        }
        let mut f = FunctionDescriptor::new(module.intern_string(name));
        f.register_count = 9;
        f.return_type = OWNER;
        let start = module.bytecode.len();
        append(&mut module, f, &ops);
        assert_eq!(
            ((id * 31) ^ after_site(&module.bytecode[start..])) % slots,
            bucket
        );
    }
    for (id, name) in ["use_first", "use_alias", "use_last"]
        .into_iter()
        .enumerate()
    {
        let mut caller = FunctionDescriptor::new(module.intern_string(name));
        caller.register_count = 4;
        caller.return_type = INT;
        append(
            &mut module,
            caller,
            &[
                I::Call {
                    dst: OUTPUT,
                    func_id: id as u32,
                    args: RegRange::default(),
                },
                I::Mov {
                    dst: BINDING,
                    src: OUTPUT,
                },
                I::LoadI {
                    dst: TEMP,
                    value: id as i64,
                },
                I::DropTyped {
                    src: BINDING,
                    type_ref: OWNER,
                },
                I::Ret { value: TEMP },
            ],
        );
    }
    module.header.function_table_count = module.functions.len() as u32;
    let wire = serialize_module(&module).unwrap();
    for order in [[0, 1, 2], [2, 1, 0], [1, 2, 0]] {
        for image in [
            InterpreterImage::from_linked(module.clone().into()).unwrap(),
            InterpreterImage::decode(&wire).unwrap(),
        ] {
            let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
            for id in order.into_iter().cycle().take(6) {
                let before = vm.state.heap.stats().clone();
                let value = vm.execute_function(FunctionId(id + 3)).unwrap();
                assert_eq!(value.try_as_i64(), Some(i64::from(id)));
                let after = vm.state.heap.stats();
                // One skipped growth in every case. Only an exclusive
                // producer transfers both header/backing pairs to the caller.
                assert_eq!(
                    after.elided_allocs - before.elided_allocs,
                    if id == 1 { 1 } else { 5 }
                );
                assert_eq!(after.total_allocs - before.total_allocs, 12);
                let frees = match (id, site) {
                    (1, Collision::Array) => 6,
                    (1, Collision::Transfer) => 8,
                    _ => 12,
                };
                assert_eq!(
                    after.total_frees - before.total_frees,
                    frees,
                    "{site:?} {id}"
                );
            }
        }
    }
}

#[test]
fn colliding_array_sites_keep_positive_and_negative_ownership_plans_separate() {
    check_collision(Collision::Array);
}

#[test]
fn colliding_record_constructors_preserve_independent_transfer_decisions() {
    check_collision(Collision::Transfer);
}

#[test]
fn a_scalar_return_ends_the_borrow_before_the_record_is_dropped() {
    check(Use::Read, false);
}

#[test]
fn a_numeric_method_may_only_discharge_the_readers_guard_for_by_value_self() {
    check(Use::NumericSelf(None), false);
    check(Use::NumericSelf(Some(Mutability::Immutable)), true);
    check(Use::NumericSelf(Some(Mutability::Mutable)), true);
}

#[test]
fn a_caller_alias_or_exporting_reader_preserves_the_field_after_drop() {
    check(Use::Alias, true);
    check(Use::ExportField, true);
}

#[test]
fn adjacent_loans_retain_only_the_field_exported_by_the_corresponding_parameter() {
    for export in [None, Some(0), Some(1)] {
        let mut module = VbcModule::new("paired_loans".into());
        let mut caller = FunctionDescriptor::new(module.intern_string("pair"));
        caller.return_type = INT;
        caller.register_count = 10;
        let mut ops = List::new();
        for (output, binding) in [(OUTPUT, BINDING), (Reg(5), Reg(6))] {
            ops.extend([
                I::Call {
                    dst: output,
                    func_id: 1,
                    args: RegRange::default(),
                },
                I::Mov {
                    dst: binding,
                    src: output,
                },
            ]);
        }
        ops.extend([
            I::Ref {
                dst: TEMP,
                src: BINDING,
            },
            I::Ref {
                dst: Reg(7),
                src: Reg(6),
            },
            I::Mov {
                dst: Reg(8),
                src: TEMP,
            },
            I::Mov {
                dst: Reg(9),
                src: Reg(7),
            },
            I::Call {
                dst: Reg(4),
                func_id: 2,
                args: RegRange::new(Reg(8), 2),
            },
            I::DropTyped {
                src: Reg(6),
                type_ref: OWNER,
            },
            I::DropTyped {
                src: BINDING,
                type_ref: OWNER,
            },
        ]);
        if export.is_some() {
            // Observe the escaped field only after both records have died.
            ops.extend([
                I::LoadI {
                    dst: Reg(7),
                    value: 16,
                },
                I::GetE {
                    arr: Reg(4),
                    idx: Reg(7),
                    dst: Reg(4),
                },
            ]);
        }
        ops.push(I::Ret { value: Reg(4) });
        append(&mut module, caller, &ops);
        producer(&mut module, 1);

        let mut reader = FunctionDescriptor::new(module.intern_string("read_pair"));
        reader.register_count = 6;
        reader.return_type = if export.is_some() {
            TypeRef::Array {
                element: Box::new(INT),
                length: 17,
            }
        } else {
            INT
        };
        let mut body = List::from(vec![I::LoadI {
            dst: Reg(4),
            value: 16,
        }]);
        for (i, name) in ["left", "right"].into_iter().enumerate() {
            reader.params.push(ParamDescriptor {
                name: module.intern_string(name),
                type_ref: TypeRef::reference(OWNER, Mutability::Immutable, CbgrTier::Tier0),
                ..Default::default()
            });
            let arr = Reg(2 + i as u16);
            body.extend([
                I::GetF {
                    obj: Reg(i as u16),
                    dst: arr,
                    field_idx: 0,
                },
                I::GetE {
                    arr,
                    idx: Reg(4),
                    dst: Reg(5),
                },
            ]);
        }
        body.push(I::Ret {
            value: export.map_or(Reg(5), |i| Reg(2 + i)),
        });
        append(&mut module, reader, &body);
        module.header.function_table_count = module.functions.len() as u32;
        let wire = serialize_module(&module).unwrap();
        for image in [
            InterpreterImage::from_linked(module.into()).unwrap(),
            InterpreterImage::decode(&wire).unwrap(),
        ] {
            let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
            assert_eq!(vm.execute_function(ENTRY).unwrap().try_as_i64(), Some(73));
            let live = vm.state.heap.allocated();
            let expected = if export.is_some() {
                2 * OBJECT_HEADER_SIZE + (3 + 32) * size_of::<Value>()
            } else {
                0
            };
            for run in 1..=3 {
                assert_eq!(vm.execute_function(ENTRY).unwrap().try_as_i64(), Some(73));
                assert_eq!(
                    vm.state.heap.allocated() - live,
                    run * expected,
                    "export={export:?}, run={run}"
                );
            }
        }
    }
}

#[test]
fn a_poll_without_a_pending_observer_cannot_change_array_ownership() {
    // The same constructor may straddle a poll at a different instruction
    // each iteration. Check every alignment of one poll interval.
    for mut vm in fixture(1, Use::Drop) {
        vm.execute_function(ENTRY).unwrap();
        let baseline = vm.state.heap.allocated();
        for start in 0..256 {
            vm.state.global_instruction_count = start;
            let before = vm.state.heap.stats().elided_allocs;
            assert_eq!(vm.execute_function(ENTRY).unwrap().try_as_i64(), Some(0));
            assert_eq!(vm.state.heap.stats().elided_allocs - before, 2, "{start}");
            assert_eq!(vm.state.heap.allocated(), baseline, "{start}");
        }
    }
}

#[test]
fn a_poll_inside_a_transfer_replays_the_precise_instruction_on_cancel() {
    use std::sync::atomic::AtomicBool;
    // Call + five initializers + 17 six-op iterations + final comparison
    // and branch + Mov + New = 112. Poll before the first CloneTyped.
    let mut observations = List::new();
    for count_instructions in [true, false] {
        let mut vm = fixture(1, Use::Drop).into_iter().next().unwrap();
        vm.execute_function(ENTRY).unwrap();
        vm.state.global_instruction_count = 255 - 112;
        vm.state.config.count_instructions = count_instructions;
        vm.state.config.cancel_flag = Some(AtomicBool::new(true).into());
        let before = vm.state.heap.stats().elided_allocs;
        let error = vm.execute_function(ENTRY).unwrap_err();
        assert_eq!(vm.state.global_instruction_count, 256);
        assert_eq!(vm.state.heap.stats().elided_allocs, before);
        let frame = vm.state.call_stack.current().unwrap();
        assert_eq!(frame.function, FunctionId(1));
        observations.push((error.to_string(), frame.pc));
    }
    assert_eq!(observations[0], observations[1]);
}

#[test]
fn direct_initial_backings_do_not_grant_retirement_across_a_caller_alias() {
    for usage in [Use::Read, Use::Alias, Use::ExportField] {
        let escaped = !matches!(usage, Use::Read);
        for mut vm in fixture(2, usage) {
            vm.state.config.timeout_ms = 0;
            vm.state.config.max_instructions = 0;
            // Keep a cold OSR probe and caller history outside the three
            // repeated measurements on the same unreset VM.
            assert_eq!(vm.execute_function(ENTRY).unwrap().try_as_i64(), Some(74));
            for _ in 0..3 {
                let before = vm.state.heap.stats().clone();
                let live = vm.state.heap.allocated();
                assert_eq!(vm.execute_function(ENTRY).unwrap().try_as_i64(), Some(74));
                let heap = &vm.state.heap;
                let after = heap.stats();
                // Both 16-slot buffers, one 32-slot intermediate, and the
                // four logical field allocations. No change to the charges.
                assert_eq!(after.total_allocs - before.total_allocs, 12);
                assert_eq!(after.elided_allocs - before.elided_allocs, 7);
                assert_eq!(
                    after.total_frees - before.total_frees,
                    if escaped { 8 } else { 12 }
                );
                let kept = 4 * OBJECT_HEADER_SIZE + (6 + 32 + 64) * size_of::<Value>();
                assert_eq!(heap.allocated() - live, if escaped { kept } else { 0 });
            }
        }
    }
}
