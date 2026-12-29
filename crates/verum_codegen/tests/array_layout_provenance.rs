//! A selected packed copy stays live across independent record cleanup.
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

use verum_codegen::llvm::{
    LlvmLoweringError, LoweringConfig, VbcToLlvmLowering, verum_llvm::context::Context,
};
use verum_vbc::{
    Instruction as I, TypeId, TypeRef, VbcModule,
    drop_plan::{self, DropPlan},
    instruction::MemSubOpcode,
};

const SOURCE: &str = r#"
    mount core.base.result.Result;

    fn snapshot(raw: &[Byte; 4]) -> Result<[Byte; 4], Int> {
        if raw[0] != 1 { return Result.Err(1); }
        Result.Ok(*raw)
    }

    fn main() -> Int {
        let mut input: [Byte; 4] = [1, 2, 4, 8];
        match snapshot(&input) {
            Result.Ok(copy) => {
                for i in 0..2 { assert_eq(copy[i], input[i]); }
                input[2] = 7;
                assert_eq(copy[2], 4);
            },
            _ => assert(false),
        }
        73
    }
"#;

fn image() -> VbcModule {
    let module = stdlib_client::module(
        "base/result.vr Result\nbase/maybe.vr Maybe\n\
         base/iterator.vr range Iterator Iterator#next IntoIterator IntoIterator#into_iter \
         Range IntoIterator@Range<Int>.into_iter Iterator@Range<Int>.next",
        SOURCE,
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()
}

fn lower(image: &VbcModule) -> Result<(), LlvmLoweringError> {
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("array_layout_provenance").with_debug_info(false),
    );
    lowering.lower_module(image)?;
    lowering.verify()
}

#[test]
fn a_loop_cleanup_preserves_only_an_independent_copy() {
    let module = source_image::specialize(image());
    let main = module
        .functions
        .iter()
        .position(|f| module.get_string(f.name) == Some("main"))
        .unwrap();
    let body = module.functions[main].instructions.as_deref().unwrap();
    let (projection, shell, payload) = body
        .iter()
        .enumerate()
        .find_map(|(pc, op)| match op {
            I::GetVariantData { variant, dst, .. } => Some((pc, *variant, *dst)),
            _ => None,
        })
        .unwrap();
    let first = body
        .iter()
        .position(|op| matches!(op, I::GetE { .. }))
        .unwrap();
    let last = body
        .iter()
        .rposition(|op| matches!(op, I::GetE { .. }))
        .unwrap();
    let I::GetE { arr, .. } = body[first] else {
        unreachable!()
    };
    assert!(matches!(body[last], I::GetE { arr: other, .. } if other == arr));
    assert!(
        body[projection..first]
            .iter()
            .any(|op| matches!(op, I::Mov { dst, src } if *dst == arr && *src == payload))
    );
    assert!(body[..first].iter().any(
        |op| matches!(op, I::MemExtended { sub_op, .. } if *sub_op == MemSubOpcode::NewByteArray.to_byte())
    ));
    let cleanup = (first..last)
        .find(|&pc| matches!(body[pc], I::DropTyped { .. }))
        .unwrap();
    let I::DropTyped {
        src: iterator,
        ref type_ref,
    } = body[cleanup]
    else {
        unreachable!()
    };
    assert!(![shell, payload, arr].contains(&iterator));
    assert!(matches!(
        drop_plan::build(&module, type_ref),
        Ok(DropPlan::Record { fields, .. }) if !fields.is_empty()
            && fields.iter().all(|field| matches!(field, DropPlan::Ignore))
    ));
    lower(&module).expect("both generic reads retain the selected copy across iterator cleanup");

    // A record cleanup cannot consume a shell or any alias of its packed
    // payload. Ignored fields alone do not establish independence.
    for alias in [shell, payload, arr] {
        let mut changed = module.clone();
        let ops = changed.functions[main].instructions.as_mut().unwrap();
        ops[cleanup] = I::DropTyped {
            src: alias,
            type_ref: type_ref.clone(),
        };
        assert!(
            matches!(
                lower(&changed),
                Err(LlvmLoweringError::UnprovenArrayStorage(_))
            ),
            "{alias:?}"
        );
    }

    // Same record declaration, different concrete field ownership.
    let mut owned = type_ref.clone();
    let TypeRef::Instantiated { args, .. } = &mut owned else {
        unreachable!()
    };
    args[0] = TypeRef::Concrete(TypeId::TEXT);
    assert!(matches!(
        drop_plan::build(&module, &owned),
        Ok(DropPlan::Record { fields, .. }) if fields.iter().any(|p| matches!(p, DropPlan::Text))
    ));
    let mut changed = module.clone();
    changed.functions[main].instructions.as_mut().unwrap()[cleanup] = I::DropTyped {
        src: iterator,
        type_ref: owned,
    };
    assert!(matches!(
        lower(&changed),
        Err(LlvmLoweringError::UnprovenArrayStorage(_))
    ));

    // The initial edge still carries the copy, the loop backedge no longer does.
    let mut changed = module.clone();
    let ops = changed.functions[main].instructions.as_mut().unwrap();
    let assertion = (first..cleanup)
        .find(|&pc| matches!(ops[pc], I::Assert { .. }))
        .unwrap();
    assert!(
        ops[assertion..cleanup]
            .iter()
            .any(|op| matches!(op, I::Jmp { offset } if *offset < 0))
    );
    ops[assertion] = I::Mov {
        dst: arr,
        src: iterator,
    };
    assert!(matches!(
        lower(&changed),
        Err(LlvmLoweringError::UnprovenArrayStorage(_))
    ));
}

#[test]
#[cfg(target_os = "macos")]
fn the_copy_still_owns_its_bytes_after_the_loop() {
    source_image::run_module(image(), |_| {});
}

const FLOAT_ARRAY_SOURCE: &str = r#"
    type Sample is { data: [Float; 4], other: [Float; 4] };

    fn check_samples(scale: Float) -> Int {
        let mut data = [0.0; 4];
        let other = [0.0; 4];
        let mut i = 0;
        while i < 4 {
            if i == 1 {
                data[i] = 7.0 / scale;
            } else {
                data[i] = scale;
            }
            i = i + 1;
        }
        let snapshot = Sample { data: data, other: other };
        data[1] = 9.0;
        assert_eq(snapshot.data[0], 2.0);
        assert_eq(snapshot.data[1], 3.5);
        assert_eq(snapshot.other[1], 0.0);
        assert_eq(data[1], 9.0);
        73
    }

    fn main() -> Int { check_samples(2.0) }
"#;

#[test]
fn a_disjoint_float_loop_preserves_the_array_layout_for_record_copy() {
    use verum_vbc::instruction::BinaryFloatOp;

    let wire = source_image::module(FLOAT_ARRAY_SOURCE);
    let entry = wire.find_function_by_name("main").unwrap();
    let mut vm =
        verum_vbc::interpreter::Interpreter::try_new_validated(wire.clone().into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));

    let module = source_image::specialize(wire);
    let function = module
        .functions
        .iter()
        .position(|f| module.get_string(f.name) == Some("check_samples"))
        .unwrap();
    let body = module.functions[function].instructions.as_deref().unwrap();
    let div = body
        .iter()
        .position(|op| {
            matches!(
                op,
                I::BinaryF {
                    op: BinaryFloatOp::Div,
                    ..
                }
            )
        })
        .unwrap();
    let (copy, owner) = body
        .iter()
        .enumerate()
        .skip(div + 1)
        .find_map(|(pc, op)| match op {
            I::CloneTyped {
                src,
                type_ref: TypeRef::Array { element, length: 4 },
                ..
            } if element.as_ref() == &TypeRef::Concrete(TypeId::FLOAT) => Some((pc, *src)),
            _ => None,
        })
        .unwrap();
    assert!(body[..div].iter().any(|op| matches!(op, I::NewList { .. })));
    assert!(
        body[div..copy]
            .iter()
            .any(|op| matches!(op, I::SetE { arr, .. } if *arr == owner))
    );
    assert!(
        body[div..copy]
            .iter()
            .any(|op| matches!(op, I::Jmp { offset } if *offset < 0))
    );
    lower(&module).expect("the floating-point operation only writes its scalar destination");
}

#[test]
#[cfg(target_os = "macos")]
fn the_float_array_in_the_record_is_independent_after_reload() {
    source_image::run(FLOAT_ARRAY_SOURCE);
}

#[test]
#[cfg(target_os = "macos")]
fn native_repeated_list_guards_the_initialized_extent_on_write_and_read() {
    use verum_llvm::values::AnyValue;

    // A packed producer in this same body prevents blanket admission of
    // generic accesses. The repeat loop must establish the word list's length.
    const PROBE: &str = r#"
        fn guarded_samples(write_at: Int, read_at: Int) -> Int {
            let mut samples = [0.0; 5];
            samples[write_at] = 3.5;
            let sample = samples[read_at];
            let codes: [Byte; 2] = [7, 73];
            assert_eq(sample, 3.5);
            codes[1] as Int
        }
    "#;
    for (write_at, read_at) in [(4, 4), (-1, 4), (5, 4), (4, -1), (4, 5)] {
        let wire = source_image::module(&format!(
            "{PROBE} fn main() -> Int {{ guarded_samples({write_at}, {read_at}) }}"
        ));
        let selected = source_image::specialize(wire.clone());
        let id = selected.find_function_by_name("guarded_samples").unwrap();
        let body = selected
            .get_function(id)
            .unwrap()
            .instructions
            .as_deref()
            .unwrap();
        assert!(body.iter().any(|op| matches!(op, I::ListPush { .. })));
        assert!(
            body.iter()
                .any(|op| matches!(op, I::MemExtended { sub_op, .. }
            if *sub_op == MemSubOpcode::NewByteArray.to_byte()))
        );
        let (store, owner) = body
            .iter()
            .enumerate()
            .find_map(|(pc, op)| match op {
                I::SetE { arr, .. } => Some((pc, *arr)),
                _ => None,
            })
            .expect("generic store into the repeated list");
        assert!(
            body[store + 1..]
                .iter()
                .any(|op| matches!(op, I::GetE { arr, .. }
            if *arr == owner))
        );

        let out = source_image::execute_module(wire, |native| {
            let ir = native
                .get_function("guarded_samples")
                .unwrap()
                .print_to_string()
                .to_string();
            let guards = ir.lines().filter(|line| {
                line.contains("array_storage_in_bounds")
                    && line.contains("icmp ult i64")
                    && line.trim_end().ends_with(", 5")
            });
            assert_eq!(guards.count(), 2, "{ir}");
        });
        if (write_at, read_at) == (4, 4) {
            assert_eq!(out.status.code(), Some(73), "{out:?}");
        } else {
            assert!(!out.status.success());
            assert!(
                verum_common::Text::from_utf8_lossy(&out.stderr)
                    .contains("Array index out of bounds"),
                "write={write_at}, read={read_at}: {out:?}"
            );
        }
    }
}

#[test]
#[cfg(target_os = "macos")]
fn repeated_float_storage_can_reuse_a_private_method_receiver() {
    use verum_llvm::values::AnyValue;
    use verum_vbc::{Reg, bytecode, instruction::RegRange, interpreter::Interpreter};

    // Make the receiver's register share the later NewList destination
    // explicitly. Register allocation in the source compiler may change.
    // The selected method supplies the write index, so skipping the call
    // would use the invalid index -1 even in the positive case.
    const PROBE: &str = r#"
        type Cursor is { at: Int };
        implement Cursor { fn position(&self) -> Int { self.at } }
        fn inspect(cursor: &Cursor, write_at: Int, read_at: Int) -> Int {
            let mut samples = [0.0; 5];
            samples[write_at] = 3.5;
            let sample = samples[read_at];
            let codes: [Byte; 2] = [7, 73];
            assert_eq(sample, 3.5);
            codes[1] as Int
        }
    "#;
    for (write_at, read_at) in [(4, 4), (5, 4), (4, -1)] {
        let mut wire = source_image::module(&format!(
            "{PROBE} fn main() -> Int {{ let it = Cursor {{ at: {write_at} }}; inspect(&it, -1, {read_at}) }}"
        ));
        let cursor = wire.types.iter().find(|ty| wire.get_type_name(ty.id).as_deref() == Some("Cursor"))
            .expect("declared cursor").id;
        let selector = wire.find_function_by_name("Cursor.position").unwrap();
        let method_id = wire.get_function(selector).unwrap().name.0;
        let id = wire.find_function_by_name("inspect").unwrap();
        let f = wire.get_function(id).unwrap();
        let start = f.bytecode_offset as usize;
        let mut ops = bytecode::decode_relocatable(&wire.bytecode[start..start + f.bytecode_length as usize])
            .unwrap();
        let receiver = ops.iter().find_map(|op| match op {
            I::NewList { dst, .. } => Some(*dst),
            _ => None,
        }).expect("fresh List");
        assert!(receiver.0 >= 3);
        ops.splice(0..0, [
            I::Mov { dst: receiver, src: Reg(0) },
            I::BindMethodReceiver { type_ref: TypeRef::Concrete(cursor) },
            I::CallM { dst: Reg(1), receiver, method_id, args: RegRange::new(Reg(0), 0) },
        ]);
        if (write_at, read_at) == (4, 4) {
            // Expose only after the final indexed use. No later VBC read
            // exists to invalidate. The final IR must still disprove the
            // earlier receiver's private-cell obligation.
            let mut exposed = wire.clone();
            let mut late = ops.clone();
            let (exit, result) = late.iter().enumerate().find_map(|(pc, op)| match op {
                I::Ret { value } => Some((pc, *value)),
                _ => None,
            }).expect("inspect returns a value");
            assert!(late[..exit].iter().any(|op| matches!(op, I::SetE { .. })));
            let dst = if result == Reg(1) { Reg(2) } else { Reg(1) };
            late.insert(exit, I::RefLocal { dst, src: receiver });
            let start = exposed.bytecode.len() as u32;
            let size = bytecode::encode_instructions_with_fixup(&late, &mut exposed.bytecode);
            let f = exposed.get_function_mut(id).unwrap();
            f.bytecode_offset = start;
            f.bytecode_length = size as u32;
            f.instructions = Some(late);
            let bytes = verum_vbc::serialize::serialize_module(&exposed).unwrap();
            let exposed = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
            let error = lower(&source_image::specialize(exposed)).unwrap_err();
            assert!(matches!(&error, LlvmLoweringError::UnprovenArrayStorage(why)
                if why.contains("call input slot address exposed")
                    && why.contains(&format!("slot r{} ", receiver.0))), "{error:?}");
        }
        let offset = wire.bytecode.len() as u32;
        let length = bytecode::encode_instructions_with_fixup(&ops, &mut wire.bytecode);
        let f = wire.get_function_mut(id).unwrap();
        f.bytecode_offset = offset;
        f.bytecode_length = length as u32;
        f.instructions = Some(ops);
        let bytes = verum_vbc::serialize::serialize_module(&wire).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let entry = wire.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
        let interpreted = vm.execute_function(entry);
        let out = source_image::execute_module(wire, |native| {
            let ir = native.get_function("inspect").unwrap().print_to_string().to_string();
            assert_eq!(ir.lines().filter(|line| line.contains("array_storage_in_bounds")
                && line.contains("icmp ult i64") && line.trim_end().ends_with(", 5")).count(), 2, "{ir}");
        });
        if (write_at, read_at) == (4, 4) {
            assert_eq!(interpreted.unwrap().try_as_i64(), Some(73));
            assert_eq!(out.status.code(), Some(73), "{out:?}");
        } else {
            let bad_index = if write_at == 4 { read_at } else { write_at };
            assert!(matches!(&interpreted,
                Err(verum_vbc::interpreter::InterpreterError::IndexOutOfBounds { index, length: 5 })
                    if *index == bad_index), "{interpreted:?}");
            assert!(!out.status.success());
            assert!(verum_common::Text::from_utf8_lossy(&out.stderr).contains("Array index out of bounds"),
                "{out:?}");
        }
    }
}

#[test]
#[cfg(target_os = "macos")]
fn native_list_indexing_stops_at_length_even_with_spare_capacity() {
    use verum_vbc::interpreter::{Interpreter, InterpreterError};

    // With no packed producer or fixed-array formal the generic List route
    // needs its own length check. Slot five is within the first allocation.
    const PROBE: &str = r#"
        fn access_samples(write_at: Int, read_at: Int) -> Int {
            let mut samples = [0.0; 5];
            samples[write_at] = 3.5;
            assert_eq(samples[read_at], 3.5);
            73
        }
    "#;
    for (write_at, read_at) in [(4, 4), (5, 5), (5, 4), (4, 5), (-1, 4), (4, -1)] {
        let wire = source_image::module(&format!(
            "{PROBE} fn main() -> Int {{ access_samples({write_at}, {read_at}) }}"
        ));
        let entry = wire.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
        let result = vm.execute_function(entry);
        let out = source_image::execute_module(wire, |_| {});
        if (write_at, read_at) == (4, 4) {
            assert_eq!(result.unwrap().try_as_i64(), Some(73));
            assert_eq!(out.status.code(), Some(73), "{out:?}");
        } else {
            let bad_index = if write_at == 4 { read_at } else { write_at };
            assert!(
                matches!(&result, Err(InterpreterError::IndexOutOfBounds { index, length: 5 })
                    if *index == bad_index),
                "write={write_at}, read={read_at}: {result:?}"
            );
            assert!(
                !out.status.success()
                    && verum_common::Text::from_utf8_lossy(&out.stderr)
                        .contains("Array index out of bounds"),
                "write={write_at}, read={read_at}: {out:?}"
            );
        }
    }
}

#[test]
#[cfg(target_os = "macos")]
fn a_selected_list_survives_short_circuit_reads_with_live_length_checks() {
    use verum_llvm::values::AnyValue;
    use verum_vbc::interpreter::{Interpreter, InterpreterError};

    for index in [2, 3, -1] {
        let wire = source_image::module(&format!(
            r#"
            fn make_group(seed: Int) -> [Int; 3] {{
                [seed, seed + 1, seed + 2]
            }}
            fn has_sample(seed: Int, wanted: Int, last: Int) -> Bool {{
                let samples = make_group(seed);
                (wanted == samples[0]) || (wanted == samples[1]) || (wanted == samples[last])
            }}
            fn main() -> Int {{
                assert(has_sample(6, 6, 3));
                assert(has_sample(6, 7, 3));
                assert(!has_sample(6, 9, 2));
                assert(has_sample(6, 8, {index}));
                73
            }}
            "#
        ));
        let selected = source_image::specialize(wire.clone());
        let producer = selected.find_function_by_name("make_group").unwrap();
        let ops = selected
            .get_function(producer)
            .unwrap()
            .instructions
            .as_deref()
            .unwrap();
        assert_eq!(
            verum_vbc::array_storage::straight_line_array_return(ops),
            Some(verum_vbc::array_storage::ArrayResultFact::List)
        );
        let entry = wire.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
        let result = vm.execute_function(entry);
        let out = source_image::execute_module(wire, |native| {
            let ir = native
                .get_function("has_sample")
                .unwrap()
                .print_to_string()
                .to_string();
            let guards = ir.lines().filter(|line| {
                line.contains("array_storage_in_bounds") && line.contains("icmp ult i64")
            });
            assert_eq!(guards.count(), 3, "{ir}");
        });
        if index == 2 {
            assert_eq!(result.unwrap().try_as_i64(), Some(73));
            assert_eq!(out.status.code(), Some(73), "{out:?}");
        } else {
            assert!(
                matches!(&result, Err(InterpreterError::IndexOutOfBounds { index: actual, length: 3 })
                    if *actual == index),
                "{result:?}"
            );
            assert!(!out.status.success());
            assert!(
                verum_common::Text::from_utf8_lossy(&out.stderr)
                    .contains("Array index out of bounds"),
                "{out:?}"
            );
        }
    }
}

#[test]
fn selected_container_diagnostics_allow_early_reads_and_stop_after_the_second_call() {
    let image = source_image::specialize(source_image::module(
        r#"
        fn make_group(seed: Int) -> [Int; 3] {
            [seed, seed + 1, seed + 2]
        }
        fn overlap(seed: Int) -> Bool {
            let left = make_group(seed);
            if left[0] == left[1] { return false; }
            let right = make_group(seed + 1);
            left[1] == right[0]
        }
        fn main() -> Int {
            assert(overlap(7));
            73
        }
        "#,
    ));
    let overlap = image.find_function_by_name("overlap").unwrap();
    let ops = image
        .get_function(overlap)
        .unwrap()
        .instructions
        .as_deref()
        .unwrap();
    let (first, arr) = ops
        .iter()
        .enumerate()
        .find_map(|(pc, op)| match op {
            I::GetE { arr, .. } => Some((pc, *arr)),
            _ => None,
        })
        .unwrap();
    let call = ops
        .iter()
        .enumerate()
        .skip(first + 1)
        .find_map(|(pc, op)| matches!(op, I::Call { .. }).then_some(pc))
        .unwrap();
    let next = ops
        .iter()
        .enumerate()
        .skip(call + 1)
        .find_map(|(pc, op)| matches!(op, I::GetE { arr: r, .. } if *r == arr).then_some(pc))
        .unwrap();
    // Earlier reads of the first result are independent of the second call.
    // Do not infer disjointness from the identical return layout.
    let Err(LlvmLoweringError::UnprovenArrayStorage(message)) = lower(&image) else {
        panic!("expected a selected-container rejection across the second call");
    };
    for expected in [
        format!("GetE r{} has no selected array storage", arr.0),
        format!("at VBC ordinal {next}"),
        format!("first observed barrier for r{}: Call at ordinal {call}", arr.0),
        format!("first unproved r{}: GetE at ordinal {next}", arr.0),
    ] {
        assert!(message.contains(expected.as_str()), "{message} (expected {expected})\n{ops:?}");
    }
}

// The VBC producer selects a repeated List only without an explicit packed
// annotation. Use a word from that array as the reader's dynamic index.
fn word_loan_image(index: i64) -> VbcModule {
    source_image::module(&format!(
        r#"
        fn shared_read(samples: &[Float; 5]) -> Float {{
            let at = samples[0] as Int;
            samples[at]
        }}
        fn probe() -> Float {{
            let mut samples = [0.0; 5];
            let mut i = 1;
            while i < 5 {{
                samples[i] = 3.5;
                i = i + 1;
            }}
            samples[0] = {index}.0;
            shared_read(&samples)
        }}
        fn main() -> Int {{
            assert_eq(probe(), 3.5);
            73
        }}
    "#
    ))
}

#[test]
fn repeated_word_loan_requires_a_proven_int_word_before_the_store() {
    use verum_vbc::{
        Reg,
        instruction::{BinaryFloatOp, BinaryIntOp, UnaryFloatOp},
        module::Constant,
    };

    let module = source_image::specialize(source_image::module(
        r#"
        fn shared_words(samples: &[Int; 5]) -> Int {
            let at = samples[0];
            samples[at]
        }
        fn probe() -> Int {
            let mut samples = [0; 5];
            samples[0] = 4;
            shared_words(&samples)
        }
        fn main() -> Int { probe() }
        "#,
    ));
    let id = module.find_function_by_name("probe").unwrap();
    let caller = module.get_function(id).unwrap();
    let body = caller.instructions.as_deref().unwrap();
    let (store, dst) = body
        .iter()
        .enumerate()
        .find_map(|(pc, op)| match op {
            I::SetE { value, .. } => Some((pc, *value)),
            _ => None,
        })
        .unwrap();
    let producer = body[..store]
        .iter()
        .rposition(|op| {
            matches!(op, I::LoadI { dst: d, value: 4 } | I::LoadSmallI { dst: d, value: 4 } if *d == dst)
        })
        .unwrap();
    let operand = Reg(caller.register_count);
    let with_input = |input: Constant, rhs: Option<I>| {
        let mut image = module.clone();
        let const_id = image.add_constant(input).0;
        let f = image.get_function_mut(id).unwrap();
        f.register_count += 1;
        let ops = f.instructions.as_mut().unwrap();
        ops[producer] = rhs.unwrap_or(I::LoadK { dst, const_id });
        // The leading definition dominates every use. No pre-existing
        // branch changes its relative offset or its target instruction.
        ops.insert(
            0,
            I::LoadK {
                dst: operand,
                const_id,
            },
        );
        image
    };
    lower(&with_input(
        Constant::Float(2.5),
        Some(body[producer].clone()),
    ))
    .expect("a disjoint floating operand does not change the Int literal");
    lower(&with_input(Constant::Int(4), None)).expect("a direct Int pool constant");
    let add = I::BinaryI {
        op: BinaryIntOp::Add,
        dst,
        a: operand,
        b: operand,
    };
    let wide = Constant::Int128 {
        raw: 1 << 80,
        signed: true,
    };
    for (input, rhs) in [
        (Constant::Float(2.5), Some(add.clone())),
        (wide.clone(), Some(add)),
        (wide, None),
        (
            Constant::Float(2.5),
            Some(I::BinaryF {
                op: BinaryFloatOp::Add,
                dst,
                a: operand,
                b: operand,
            }),
        ),
        (
            Constant::Float(2.5),
            Some(I::UnaryF {
                op: UnaryFloatOp::Neg,
                dst,
                src: operand,
            }),
        ),
    ] {
        let error = lower(&with_input(input, rhs)).expect_err("a Float or i128 cannot certify Int");
        assert!(
            matches!(&error, LlvmLoweringError::UnprovenArrayStorage(reason)
                if reason.contains("shared_words") && reason.contains("selected argument storage")),
            "{error:?}"
        );
    }
}

#[test]
fn repeated_word_loan_cannot_be_promoted_to_a_jit_root() {
    use verum_codegen::llvm::jit;
    use verum_llvm::module::Linkage;

    let module = source_image::specialize(word_loan_image(4));
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("sealed_input").with_debug_info(false),
    );
    lower.lower_module(&module).unwrap();
    lower.prepare_for_optimization(true).unwrap();
    let image = lower.into_module();
    let reader = image.get_function("shared_read").unwrap();
    assert!(matches!(
        reader.get_linkage(),
        Linkage::Internal | Linkage::Private
    ));
    let signature = reader.get_type();
    // Match the actual physical ABI. Only the caller's storage evidence is missing.
    let error = jit::prepare(image, &[("shared_read", signature)]).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("JIT entry shared_read requires a closed set of native callers"),
        "{error}"
    );
}

#[test]
fn repeated_word_loan_requires_the_actual_complete_producer_and_read_only_callee() {
    use verum_vbc::Reg;
    let module = source_image::specialize(word_loan_image(4));
    let caller = module.find_function_by_name("probe").unwrap();
    let reader = module.find_function_by_name("shared_read").unwrap();
    let body = module
        .get_function(caller)
        .unwrap()
        .instructions
        .as_deref()
        .unwrap();
    let init = body
        .iter()
        .position(|op| matches!(op, I::NewList { .. }))
        .unwrap();
    let update = body
        .iter()
        .position(|op| matches!(op, I::SetE { .. }))
        .unwrap();
    let I::SetE { arr: owner, .. } = body[update] else {
        unreachable!()
    };
    let loan = body
        .iter()
        .position(|op| matches!(op, I::Ref { src, .. } if *src == owner))
        .unwrap();
    let I::Ref { dst, src } = body[loan] else {
        unreachable!()
    };
    assert!(
        body[init..update]
            .iter()
            .any(|op| matches!(op, I::ListPush { .. }))
    );
    assert!(
        body[loan + 1..]
            .iter()
            .any(|op| matches!(op, I::Call { .. }))
    );
    let reject = |m: &VbcModule| {
        let err = lower(m).expect_err("every incoming object must be established");
        assert!(
            matches!(&err, LlvmLoweringError::UnprovenArrayStorage(_)),
            "{err:?}"
        );
    };
    lower(&module).expect("completed repeat, bounded update loop and shared read");
    let mut short = module.clone();
    let ops = short
        .get_function_mut(caller)
        .unwrap()
        .instructions
        .as_mut()
        .unwrap();
    let count = match ops[init - 1] {
        I::LoadI { dst, value: 5 } | I::LoadSmallI { dst, value: 5 } => dst,
        ref op => panic!("missing extent: {op:?}"),
    };
    ops[init - 1] = I::LoadI {
        dst: count,
        value: 4,
    };
    reject(&short);
    // The array assignment evaluates its RHS, then materializes index 0.
    // Keep the independent index load but replace the Float producer
    // with a word of the same width and a different scalar type.
    let final_store = body
        .iter()
        .rposition(|op| matches!(op, I::SetE { arr, .. } if *arr == owner))
        .unwrap();
    let I::SetE { idx, value, .. } = body[final_store] else {
        unreachable!()
    };
    assert!(matches!(body[final_store - 1],
        I::LoadI { dst, value: 0 } | I::LoadSmallI { dst, value: 0 } if dst == idx && dst != value));
    assert!(matches!(body[final_store - 2], I::LoadK { dst, .. } if dst == value));
    let mut clobbered = module.clone();
    clobbered
        .get_function_mut(caller)
        .unwrap()
        .instructions
        .as_mut()
        .unwrap()[final_store - 2] = I::LoadI {
        dst: value,
        value: 4,
    };
    reject(&clobbered);
    for (pc, changed) in [
        (loan, I::RefMut { dst, src }),
        (update, I::LoadUnit { dst: owner }),
    ] {
        let mut invalid = module.clone();
        invalid
            .get_function_mut(caller)
            .unwrap()
            .instructions
            .as_mut()
            .unwrap()[pc] = changed;
        reject(&invalid);
    }
    let mut write = module.clone();
    let ops = write
        .get_function_mut(reader)
        .unwrap()
        .instructions
        .as_mut()
        .unwrap();
    let read = ops
        .iter_mut()
        .find(|op| matches!(op, I::GetE { arr: Reg(0), .. }))
        .unwrap();
    let I::GetE { idx, .. } = *read else {
        unreachable!()
    };
    *read = I::SetE {
        arr: Reg(0),
        idx,
        value: idx,
    };
    reject(&write);
}

#[test]
#[cfg(target_os = "macos")]
fn repeated_word_loan_carries_float_bits_and_checks_the_dynamic_index() {
    use verum_llvm::values::AnyValue;
    use verum_vbc::interpreter::{Interpreter, InterpreterError};
    for index in [4, 5, -1] {
        let wire = word_loan_image(index);
        let entry = wire.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
        let result = vm.execute_function(entry);
        let out = source_image::execute_module(wire, |native| {
            let ir = native
                .get_function("shared_read")
                .unwrap()
                .print_to_string()
                .to_string();
            assert!(ir.contains("fixed_list_value"), "{ir}");
            assert!(
                ir.lines()
                    .any(|line| line.contains("array_storage_in_bounds")
                        && line.contains("icmp ult i64")
                        && line.trim_end().ends_with(", 5")),
                "{ir}"
            );
        });
        if index == 4 {
            assert_eq!(result.unwrap().try_as_i64(), Some(73));
            assert_eq!(out.status.code(), Some(73), "{out:?}");
        } else {
            assert!(
                matches!(&result, Err(InterpreterError::IndexOutOfBounds { index: actual, length: 5 }) if *actual == index),
                "{result:?}"
            );
            assert!(!out.status.success());
            assert!(
                verum_common::Text::from_utf8_lossy(&out.stderr)
                    .contains("Array index out of bounds"),
                "{out:?}"
            );
        }
    }
}

#[test]
fn repeated_word_loan_rejects_a_second_unproved_call_and_a_stale_formal() {
    use verum_vbc::{Reg, types::Mutability};
    let input = source_image::module(
        r#"
        fn inspect(samples: &[Float; 5]) -> Float { samples[4] }
        fn first() -> Float { let a = [1.0; 5]; inspect(&a) }
        fn second() -> Float { let b = [2.0; 5]; inspect(&b) }
        fn main() -> Int {
            assert_eq(first(), 1.0);
            assert_eq(second(), 2.0);
            73
        }
    "#,
    );
    let good = source_image::specialize(input);
    let reader = good.find_function_by_name("inspect").unwrap();
    let supplier = good.find_function_by_name("second").unwrap();
    let reject = |m: &VbcModule| {
        let error = lower(m).expect_err("both callers and the declared ABI must agree");
        assert!(
            matches!(&error, LlvmLoweringError::UnprovenArrayStorage(_)),
            "{error:?}"
        );
    };
    lower(&good).expect("two independent, complete incoming lists");

    // Leave the first caller and its observed physical owner intact.
    let mut no_loan = good.clone();
    let ops = no_loan
        .get_function_mut(supplier)
        .unwrap()
        .instructions
        .as_mut()
        .unwrap();
    let site = ops
        .iter()
        .position(|op| matches!(op, I::Ref { .. }))
        .unwrap();
    let I::Ref { dst, src } = ops[site] else {
        unreachable!()
    };
    ops[site] = I::RefLocal { dst, src };
    reject(&no_loan);

    let mut missing = good.clone();
    missing.get_function_mut(reader).unwrap().semantic_params = None;
    reject(&missing);
    let mut wrong = good.clone();
    let formal = wrong.get_function_mut(reader).unwrap();
    let Some(TypeRef::Reference { mutability, .. }) =
        &mut formal.semantic_params.as_mut().unwrap()[0]
    else {
        unreachable!()
    };
    *mutability = Mutability::Mutable;
    reject(&wrong);

    // The loan must also fail if the final LLVM alloca can escape after
    // the use. This is outside the local live range used by the VBC proof.
    let mut late = good.clone();
    let f = late.get_function_mut(supplier).unwrap();
    let local = Reg(f.register_count);
    f.register_count += 1;
    let ops = f.instructions.as_mut().unwrap();
    let exit = ops
        .iter()
        .position(|op| matches!(op, I::Ret { .. }))
        .unwrap();
    assert!(exit > site);
    ops.insert(exit, I::RefLocal { dst: local, src });
    let error = lower(&late).expect_err("owner cell address must stay private");
    assert!(
        matches!(&error, LlvmLoweringError::UnprovenArrayStorage(why)
        if why.contains("call input slot address exposed") && why.contains(&format!("slot r{} ", src.0))),
        "{error:?}"
    );
}
