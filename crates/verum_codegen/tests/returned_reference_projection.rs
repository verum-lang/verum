//! T1573: native reference representation survives generic sum projections.
use verum_codegen::llvm::{LoweringConfig, RefTier, VbcToLlvmLowering};
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_llvm::{
    context::Context,
    targets::{InitializationConfig, Target},
    values::AnyValue,
};
use verum_vbc::codegen::VbcCodegen;

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[allow(dead_code)]
#[path = "support/native_library.rs"]
mod native_library;

const SOURCE: &str = r#"
    type Parcel<T> is Absent | Present(T);
    type Cell is { padding: Int, value: Int };
    fn borrow_payload<T>(p: &Parcel<T>) -> Parcel<&T> {
        match p { Parcel.Present(ref value) => Parcel.Present(value), Parcel.Absent => Parcel.Absent }
    }
    fn project<T>(p: Parcel<T>) -> T {
        match p { Parcel.Present(value) => value, Parcel.Absent => panic("absent") }
    }
    fn first(p: &Parcel<Cell>) -> &Cell { project(borrow_payload(p)) }
    fn forward(p: &Parcel<Cell>) -> &Cell { first(p) }
    fn scalar_first(p: &Parcel<Int>) -> &Int { project(borrow_payload(p)) }
    fn scalar_forward(p: &Parcel<Int>) -> &Int { scalar_first(p) }
    fn value_first(p: Parcel<Int>) -> Int { project(p) }
    fn value_forward(p: Parcel<Int>) -> Int { value_first(p) }
    fn record_read(p: &Parcel<Cell>) -> Int { forward(p).value }
    fn scalar_read(p: &Parcel<Int>) -> Int { *scalar_forward(p) }
    fn value_read(p: Parcel<Int>) -> Int { value_forward(p) }
    implement Cell { fn read(&self) -> Int { self.value } }
    fn method_read(p: &Parcel<Cell>) -> Int { forward(p).read() }
    fn mut_first(p: &mut Parcel<Int>) -> &mut Int {
        match p { Parcel.Present(ref mut value) => value, Parcel.Absent => panic("absent") }
    }
    fn mut_forward(p: &mut Parcel<Int>) -> &mut Int { mut_first(p) }
    fn original_write(p: &mut Parcel<Int>, replacement: Int) { *mut_forward(p) = replacement; }
    type RefCell is { link: &Int };
    fn held_reference(p: &RefCell) -> &Int { p.link }
    fn held_read(p: &RefCell) -> Int { *held_reference(p) }
    fn mixed(p: &Parcel<Cell>, other: &Cell, choose: Bool) -> &Cell {
        if choose { forward(p) } else { other }
    }
    fn mixed_read(p: &Parcel<Cell>, other: &Cell, choose: Bool) -> Int { mixed(p, other, choose).value }
    fn replace(p: &mut Parcel<&Cell>, replacement: &Cell) {
        match p { Parcel.Present(ref mut value) => *value = replacement, Parcel.Absent => {} }
    }
    fn read_effect_forward(p: &Cell, storage: &mut Parcel<&Cell>, replacement: &Cell) -> &Cell {
        let observed = p.value;
        replace(storage, replacement);
        p
    }
    fn mixed_effect_identity(p: &Parcel<Cell>, storage: &mut Parcel<&Cell>, replacement: &Cell) -> &Cell {
        read_effect_forward(forward(p), storage, replacement)
    }
    fn read_before_write(p: &mut Parcel<&Cell>, replacement: &Cell) -> &Cell {
        let saved = project(*p);
        replace(p, replacement);
        saved
    }
    fn read_after_write(p: &mut Parcel<&Cell>, replacement: &Cell) -> &Cell {
        replace(p, replacement);
        project(*p)
    }
    fn before_mutation_read(p: &Parcel<Cell>, replacement: &Cell) -> Int {
        let wrapped = borrow_payload(p);
        read_before_write(wrapped, replacement).value
    }
    fn after_mutation_read(p: &Parcel<Cell>, replacement: &Cell) -> Int {
        let wrapped = borrow_payload(p);
        read_after_write(wrapped, replacement).value
    }
    fn record_mut_first(p: &mut Parcel<Cell>) -> &mut Cell {
        match p { Parcel.Present(ref mut value) => value, Parcel.Absent => panic("absent") }
    }
    fn record_mut_forward(p: &mut Parcel<Cell>) -> &mut Cell { record_mut_first(p) }
    fn original_record_write(p: &mut Parcel<Cell>, replacement: Int) { record_mut_forward(p).value = replacement; }
    type Holder is { cell: Cell };
    fn direct_cell_ref(holder: &Holder) -> &Cell { &holder.cell }
    fn already_loaded(holder: &Holder) -> Int { return direct_cell_ref(holder).value; }
    type Factory is ();
    implement Factory { fn make(p: &Parcel<Cell>) -> &Cell { forward(p) } }
    fn static_read(factory: &Factory, p: &Parcel<Cell>) -> Int { factory.make(p).value }
    fn recursive(p: &Parcel<Cell>) -> &Cell { recursive(p) }
    fn recursive_read(p: &Parcel<Cell>) -> Int { recursive(p).value }

"#;

fn with_ir(check: impl FnOnce(&Context, &str)) {
    with_source_ir(SOURCE, check);
}

fn with_source_ir(source: &str, check: impl FnOnce(&Context, &str)) {
    let ast = Parser::new(source).parse_module().expect("source parses");
    let vbc = VbcCodegen::new().compile_module(&ast).expect("source VBC");
    with_vbc_ir(&vbc, check);
}

fn with_vbc_ir(vbc: &verum_vbc::VbcModule, check: impl FnOnce(&Context, &str)) {
    if std::env::var_os("VERUM_REFERENCE_TEST_TRACE").is_some() {
        for f in &vbc.functions {
            eprintln!(
                "{} {:?} {:?}",
                vbc.get_string(f.name).unwrap(),
                f.params.iter().map(|p| &p.type_ref).collect::<List<_>>(),
                f.instructions
            );
        }
    }
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("returned_refs")
            .with_default_tier(RefTier::Tier1)
            .with_debug_info(false),
    );
    lower.lower_module(vbc).expect("source LLVM");
    lower.module().verify().expect("complete source and runtime IR");
    let mut ir = Text::new();
    for descriptor in &vbc.functions {
        let name = vbc.get_string(descriptor.name).expect("name");
        let function = lower.module().get_function(name).expect(name);
        assert!(function.verify(true), "{name}");
        ir.push_str(function.print_to_string().to_str().expect("source IR"));
    }
    check(&context, &ir);
}

#[test]
fn source_projection_preserves_the_original_record_cell() {
    Target::initialize_native(&InitializationConfig::default()).expect("native target");
    // The typed copy and cleanup paths for project<T> need its concrete
    // witnesses, as well as the runtime providers reachable from those paths.
    let mut source = Text::from(SOURCE);
    source.push_str(
        r#"
        fn scalar_packet(value: Int) -> Parcel<Int> { Parcel.Present(value) }
        fn reference_packet(cell: &Cell) -> Parcel<&Cell> { Parcel.Present(cell) }
        fn retire_packet(packet: Parcel<&Cell>) {}
        "#,
    );
    let vbc = source_image::specialize(source_image::module(&source));
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("returned_refs")
            .with_default_tier(RefTier::Tier1)
            .with_debug_info(false),
    );
    lower.lower_module(&vbc).expect("specialized source LLVM");
    let module = lower.into_module();
    module.verify().expect("complete source and runtime IR");
    // Check the actual code we are about to execute. A missing load would
    // read object fields relative to the payload slot, outside its bounds.
    for (name, expected) in [
        ("record_read", true),
        ("before_mutation_read", true),
        ("after_mutation_read", false),
    ] {
        let body = module.get_function(name).expect(name).print_to_string();
        assert_eq!(
            body.to_str().unwrap().contains("reference_value_load"), expected,
            "incorrect value view for {name}: {body}"
        );
    }
    let exports = [
        ("forward", "projection_forward"),
        ("record_read", "projection_record_read"),
        ("method_read", "projection_method_read"),
        ("static_read", "projection_static_read"),
        ("original_record_write", "projection_original_record_write"),
        ("already_loaded", "projection_already_loaded"),
        ("read_before_write", "projection_read_before_write"),
        ("read_after_write", "projection_read_after_write"),
        ("before_mutation_read", "projection_before_mutation_read"),
        ("after_mutation_read", "projection_after_mutation_read"),
        ("reference_packet", "projection_reference_packet"),
        ("retire_packet", "projection_retire_packet"),
        ("scalar_read", "projection_scalar_read"),
        ("value_read", "projection_value_read"),
        ("scalar_packet", "projection_scalar_packet"),
        ("original_write", "projection_original_write"),
        ("held_read", "projection_held_read"),
    ];
    let check_projection = |library: Projection<'_, '_>| {
        let mut cell = [0_u64, 0, 0, 11, 73];
        let mut parcel = [0_u64; 8];
        parcel[3] = 1; // tag=Present, payload follows the variant data header.
        parcel[4] = cell.as_mut_ptr() as u64;
        // SAFETY: each entry below uses its source ABI of 64-bit words and
        // either a word or unit result. The borrowed stack records and their
        // payload slots outlive all calls. Consumed sums use native allocations.
        unsafe {
            let forward = library
                .get::<unsafe extern "C" fn(u64) -> u64>(b"projection_forward")
                .unwrap();
            assert_eq!(
                forward(parcel.as_mut_ptr() as u64),
                parcel.as_mut_ptr().add(4) as u64
            );
            let read = library
                .get::<unsafe extern "C" fn(u64) -> u64>(b"projection_record_read")
                .unwrap();
            assert_eq!(read(parcel.as_mut_ptr() as u64), 73);
            let method = library
                .get::<unsafe extern "C" fn(u64) -> u64>(b"projection_method_read")
                .unwrap();
            assert_eq!(method(parcel.as_mut_ptr() as u64), 73);
            let static_read = library
                .get::<unsafe extern "C" fn(u64, u64) -> u64>(b"projection_static_read")
                .unwrap();
            assert_eq!(static_read(0, parcel.as_mut_ptr() as u64), 73);
            let write_record = library
                .get::<unsafe extern "C" fn(u64, u64)>(b"projection_original_record_write")
                .unwrap();
            write_record(parcel.as_mut_ptr() as u64, 79);
            assert_eq!(cell[4], 79);
            assert_eq!(parcel[4], cell.as_mut_ptr() as u64);
            std::ptr::write_volatile(cell.as_mut_ptr().add(4), 73);
            let mut holder = [0_u64, 0, 0, cell.as_mut_ptr() as u64];
            let loaded = library
                .get::<unsafe extern "C" fn(u64) -> u64>(b"projection_already_loaded")
                .unwrap();
            assert_eq!(loaded(holder.as_mut_ptr() as u64), 73);
            let mut replacement = [0_u64, 0, 0, 17, 97];
            let before = library
                .get::<unsafe extern "C" fn(u64, u64) -> u64>(b"projection_read_before_write")
                .unwrap();
            let after = library
                .get::<unsafe extern "C" fn(u64, u64) -> u64>(b"projection_read_after_write")
                .unwrap();
            let before_read = library
                .get::<unsafe extern "C" fn(u64, u64) -> u64>(b"projection_before_mutation_read")
                .unwrap();
            let after_read = library
                .get::<unsafe extern "C" fn(u64, u64) -> u64>(b"projection_after_mutation_read")
                .unwrap();
            assert_eq!(
                before_read(parcel.as_mut_ptr() as u64, replacement.as_mut_ptr() as u64),
                73
            );
            assert_eq!(
                after_read(parcel.as_mut_ptr() as u64, replacement.as_mut_ptr() as u64),
                97
            );
            let original_cell = parcel.as_mut_ptr().add(4) as u64;
            let make_packet = library
                .get::<unsafe extern "C" fn(u64) -> u64>(b"projection_reference_packet")
                .unwrap();
            let retire = library
                .get::<unsafe extern "C" fn(u64)>(b"projection_retire_packet")
                .unwrap();
            let packet = make_packet(original_cell);
            let payload = (packet as *mut u64).add(4);
            assert_eq!(payload.read(), original_cell);
            assert_eq!(before(packet, replacement.as_mut_ptr() as u64), original_cell);
            assert_eq!(payload.read(), replacement.as_mut_ptr() as u64);
            payload.write(original_cell);
            assert_eq!(
                after(packet, replacement.as_mut_ptr() as u64),
                replacement.as_mut_ptr() as u64
            );
            retire(packet);
            parcel[4] = 73;
            let scalar = library
                .get::<unsafe extern "C" fn(u64) -> u64>(b"projection_scalar_read")
                .unwrap();
            assert_eq!(scalar(parcel.as_mut_ptr() as u64), 73);
            let value = library
                .get::<unsafe extern "C" fn(u64) -> u64>(b"projection_value_read")
                .unwrap();
            // value_read owns its parameter and runs typed cleanup. Never
            // let it retire the borrowed stack fixture used by original_write.
            let make_scalar = library
                .get::<unsafe extern "C" fn(u64) -> u64>(b"projection_scalar_packet")
                .unwrap();
            assert_eq!(value(make_scalar(73)), 73);
            let write = library
                .get::<unsafe extern "C" fn(u64, u64)>(b"projection_original_write")
                .unwrap();
            write(parcel.as_mut_ptr() as u64, 91);
            assert_eq!(parcel[4], 91);
            let mut original = 37_u64;
            let mut holder = [0_u64, 0, 0, (&mut original as *mut u64) as u64];
            let held = library
                .get::<unsafe extern "C" fn(u64) -> u64>(b"projection_held_read")
                .unwrap();
            assert_eq!(held(holder.as_mut_ptr() as u64), 37);
        }
    };
    // Both engines execute the same generated wrappers, concrete source
    // bodies, allocator and typed deallocation. The linked check runs first.
    native_library::with_lowered_library(&context, &module, &exports, |linked| {
        let word = context.i64_type();
        let unit = context.void_type();
        let entries = exports.map(|(name, exported)| {
            let signature = match name {
                "original_record_write" | "original_write" => unit.fn_type(&[word.into(); 2], false),
                "retire_packet" => unit.fn_type(&[word.into()], false),
                "static_read" | "read_before_write" | "read_after_write" | "before_mutation_read"
                | "after_mutation_read" => word.fn_type(&[word.into(); 2], false),
                _ => word.fn_type(&[word.into()], false),
            };
            (exported, signature)
        });
        check_projection(Projection::Linked(linked));
        let jit = verum_codegen::llvm::jit::prepare(module.clone(), &entries).expect("linked JIT image");
        check_projection(Projection::Jit(&jit));
    });
}

enum Projection<'a, 'ctx> {
    Linked(&'a libloading::Library),
    Jit(&'a verum_llvm::execution_engine::ExecutionEngine<'ctx>),
}

impl Projection<'_, '_> {
    /// The caller must use the checked entry signature and keep the image
    /// alive until all calls have returned.
    unsafe fn get<F: Copy + verum_llvm::execution_engine::UnsafeFunctionPointer>(
        &self, name: &[u8],
    ) -> Result<F, Text> {
        // SAFETY: check_projection uses only the generated exports above.
        unsafe {
            match self {
                Self::Linked(image) => image.get::<F>(name).map(|entry| *entry)
                    .map_err(|error| error.to_string().into()),
                Self::Jit(engine) => engine.get_function::<F>(std::str::from_utf8(name).unwrap())
                    .map(|entry| entry.as_raw()).map_err(|error| error.to_string().into()),
            }
        }
    }
}

#[test]
fn unknown_and_value_results_do_not_gain_speculative_loads() {
    with_ir(|_, ir| {
        for name in [
            "value_read",
            "held_read",
            "mixed_read",
            "mixed_effect_identity",
            "recursive_read",
            "after_mutation_read",
            "already_loaded",
        ] {
            let marker = Text::from(format!("@{name}("));
            let function = ir
                .split(marker.as_str())
                .nth(1)
                .expect(name)
                .split("\n}")
                .next()
                .unwrap();
            assert!(
                !function.contains("reference_value_load"),
                "{name}: {function}"
            );
        }
    });
}

#[test]
fn actual_native_replacement_is_opaque_even_with_a_readable_reference_body() {
    let mut source = Text::from(SOURCE);
    source.push_str(
        r#"    type Trap is { packet: &Parcel<Cell> };
    implement Trap { fn hash_value(&self) -> &Cell { forward(self.packet) } }
    fn intercepted_read(trap: &Trap) -> Int { trap.hash_value().value }
"#,
    );
    use verum_vbc::instruction::{Instruction, RegRange};
    fn body<'a>(ir: &'a str, name: &str) -> &'a str {
        let marker = format!("@{name}(");
        let header = ir.lines()
            .find(|line| line.starts_with("define ") && line.contains(marker.as_str()))
            .expect(name);
        ir.split_once(header).unwrap().1.split_once("\n}").unwrap().0
    }
    let ast = Parser::new(&source).parse_module().expect("source parses");
    let mut vbc = VbcCodegen::new().compile_module(&ast).expect("source VBC");
    let method = vbc.find_function_by_name("Trap.hash_value").unwrap();
    let reader = vbc.find_function_by_name("intercepted_read").unwrap();
    assert_eq!(vbc.source_instance_method("Trap.hash_value", 0), Some(method));
    with_vbc_ir(&vbc, |_, ir| {
        let caller = body(ir, "intercepted_read");
        assert!(caller.contains("@Trap.hash_value("), "{caller}");
        assert!(caller.contains("reference_value_load"), "{caller}");
        assert!(!caller.contains("verum_generic_hash"), "{caller}");
    });

    // Model the erased CallM form. Only the invocation loses its exact
    // declaration. Keep the target's source header, instructions, receiver,
    // destination and following field projection intact. Inspect IR only.
    let selector = vbc.strings.intern("hash_value");
    assert!(vbc.source_instance_method("hash_value", 0).is_none());
    let mut ops = vbc.get_function(reader).unwrap().instructions.clone().unwrap();
    let mut changed = 0;
    for op in &mut ops {
        if let Instruction::Call { dst, func_id, args } = op
            && *func_id == method.0
        {
            assert_eq!(args.count, 1);
            *op = Instruction::CallM {
                dst: *dst,
                receiver: args.start,
                method_id: selector.0,
                args: RegRange { start: args.start, count: 0 },
            };
            changed += 1;
        }
    }
    assert_eq!(changed, 1);
    let offset = vbc.bytecode.len() as u32;
    let length = verum_vbc::bytecode::encode_instructions_with_fixup(&ops, &mut vbc.bytecode);
    let caller = vbc.get_function_mut(reader).unwrap();
    caller.bytecode_offset = offset;
    caller.bytecode_length = length as u32;
    caller.instructions = Some(ops);
    verum_vbc::validate::validate_module(&vbc).expect("valid erased call");
    with_vbc_ir(&vbc, |_, ir| {
        let readable = body(ir, "Trap.hash_value");
        assert!(readable.contains("@forward("), "{readable}");
        let caller = body(ir, "intercepted_read");
        assert!(caller.contains("@verum_generic_hash("), "{caller}");
        assert!(!caller.contains("@Trap.hash_value("), "{caller}");
        assert!(
            !caller.contains("reference_value_load"),
            "runtime replacement cannot inherit the source reference summary: {caller}"
        );
    });
}

#[test]
fn a_source_word_name_preserves_the_selected_reference_producer() {
    let mut source = Text::from(SOURCE);
    source.push_str(
        r#"
    fn __load_i64(p: &Parcel<Cell>) -> &Cell { forward(p) }
    fn source_word_read(p: &Parcel<Cell>) -> Int { __load_i64(p).value }
"#,
    );
    with_source_ir(&source, |_, ir| {
        let caller = ir.split_once("@source_word_read(").unwrap().1.split_once("\n}").unwrap().0;
        assert!(caller.contains("@__load_i64("), "{caller}");
        assert!(caller.contains("reference_value_load"), "{caller}");
    });
}

#[test]
fn a_real_eager_adapter_is_not_loaded_again() {
    with_ir(|_, ir| {
        let caller = ir
            .split("@already_loaded(")
            .nth(1)
            .expect("caller")
            .split("\n}")
            .next()
            .unwrap();
        assert!(
            caller.contains("ret_slot_load"),
            "control must exercise the existing emitted load: {caller}"
        );
        assert!(
            !caller.contains("reference_value_load"),
            "already-loaded carrier must not inherit the raw slot fact: {caller}"
        );
    });
}

#[test]
fn release_effects_kill_future_storage_projections_not_saved_words() {
    let mut source = Text::from(SOURCE);
    source.push_str(
        r#"
        fn project_then_release(p: Parcel<&Cell>, disposable: Cell) -> &Cell {
            let saved = project(p);
            drop(disposable);
            saved
        }
        fn release_then_project(p: Parcel<&Cell>, disposable: Cell) -> &Cell {
            drop(disposable);
            project(p)
        }
        fn before_release_read(p: &Parcel<Cell>, disposable: Cell) -> Int {
            let wrapped = borrow_payload(p);
            project_then_release(wrapped, disposable).value
        }
        fn after_release_read(p: &Parcel<Cell>, disposable: Cell) -> Int {
            let wrapped = borrow_payload(p);
            release_then_project(wrapped, disposable).value
        }
    "#,
    );
    with_source_ir(&source, |_, ir| {
        let before = ir
            .split("@before_release_read(")
            .nth(1)
            .unwrap()
            .split("\n}")
            .next()
            .unwrap();
        let after = ir
            .split("@after_release_read(")
            .nth(1)
            .unwrap()
            .split("\n}")
            .next()
            .unwrap();
        assert!(
            before.contains("reference_value_load"),
            "saved word remains a slot: {before}"
        );
        assert!(
            !after.contains("reference_value_load"),
            "DropRef may invalidate future aggregate reads: {after}"
        );
    });
}

#[test]
fn a_foreign_write_invalidates_subsequent_aggregate_projections() {
    let mut source = Text::from(SOURCE);
    source.push_str(
        r#"
        extern "C" { fn bzero(address: *mut Byte, size: USize); }
        fn clear_then_project(p: Parcel<&Cell>, address: *mut Byte, size: USize) -> &Cell {
            unsafe { bzero(address, size); }
            project(p)
        }
        fn after_foreign_write(p: &Parcel<Cell>, address: *mut Byte, size: USize) -> Int {
            let wrapped = borrow_payload(p);
            clear_then_project(wrapped, address, size).value
        }
    "#,
    );
    with_source_ir(&source, |_, ir| {
        let body = ir
            .split("@after_foreign_write(")
            .nth(1)
            .unwrap()
            .split("\n}")
            .next()
            .unwrap();
        assert!(body.contains("@clear_then_project("), "{body}");
        assert!(!body.contains("reference_value_load"), "{body}");
    });
}
