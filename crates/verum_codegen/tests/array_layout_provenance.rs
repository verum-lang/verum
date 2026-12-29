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
