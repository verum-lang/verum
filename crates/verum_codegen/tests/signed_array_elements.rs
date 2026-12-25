//! T1706: signed element meaning through actual source and decoded-wire LLVM JIT.
//! Bounded fixture allocations only; no CLI, AOT or allocator-lifecycle claim.
use std::cell::{Cell, RefCell};
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_common::{Heap, List, Set, Text};
use verum_fast_parser::Parser;
use verum_llvm::{
    OptimizationLevel,
    context::Context,
    memory_buffer::MemoryBuffer,
    module::Module,
    targets::{InitializationConfig, Target},
    values::AnyValue,
};
use verum_vbc::{
    codegen::VbcCodegen, deserialize::deserialize_module, module::VbcModule,
    serialize::serialize_module,
};

// T5942: the exception handler stack belongs to the runtime, outside the
// 4 KiB object budget. Pin the ExecutionContext ABI from platform_ir::EC_SIZE.
const EXECUTION_CONTEXT_BYTES: u64 = 248_400;
const ALLOCATORS: &[&str] = &["verum_alloc", "verum_os_alloc"];

thread_local! {
    static INITIALIZING_CONTEXT: Cell<bool> = const { Cell::new(false) };
    static ALLOCATIONS: RefCell<List<(u64, Heap<[u64]>)>> = RefCell::new(List::new());
    static DEALLOCATIONS: RefCell<List<(usize, u64)>> = RefCell::new(List::new());
}
extern "C" fn allocate(size: u64) -> *mut u64 {
    if INITIALIZING_CONTEXT.replace(false) {
        assert_eq!(size, EXECUTION_CONTEXT_BYTES, "unexpected context extent");
    } else {
        assert!(size <= 4096, "signed-array fixture requested {size} bytes");
    }
    ALLOCATIONS.with(|allocations| {
        let mut bytes = List::from_elem(0u64, size.max(8).div_ceil(8) as usize).into_boxed_slice();
        let pointer = bytes.as_mut_ptr();
        allocations.borrow_mut().push((size, bytes));
        pointer
    })
}

// Keep memory alive until the JIT is gone. Every release must be matched to
// the exact owner in its test without passing host storage to native free.
extern "C" fn record_deallocation(pointer: *mut u8, size: u64) {
    DEALLOCATIONS.with(|calls| calls.borrow_mut().push((pointer as usize, size)));
}

fn source(source: &str) -> VbcModule {
    VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().expect("grammar"))
        .expect("source VBC")
}

fn decoded_wire(module: &VbcModule) -> VbcModule {
    let mut wire = deserialize_module(&serialize_module(module).expect("wire")).expect("reload");
    // The native API consumes decoded bodies, as does the real archive loader.
    for function in &mut wire.functions {
        let start = function.bytecode_offset as usize;
        let end = start + function.bytecode_length as usize;
        let mut instructions = verum_vbc::bytecode::decode_instructions(&wire.bytecode[start..end])
            .expect("decode body");
        verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut instructions);
        function.instructions = Some(instructions);
    }
    wire
}

fn reachable_ir(module: &Module, root: &str) -> Text {
    let mut text = Text::new();
    let full = module.print_to_string();
    for line in full.to_str().expect("IR UTF8").lines() {
        if line.starts_with("target ")
            || line.starts_with("attributes #")
            || (line.starts_with('%') && line.contains(" = type "))
        {
            text.push_str(line);
            text.push('\n');
        }
    }
    for name in ALLOCATORS {
        text.push_str(&format!("declare ptr @{name}(i64)\n"));
    }
    text.push_str("declare void @verum_dealloc(ptr, i64)\n");
    let mut pending: List<Text> = [Text::from(root)].into_iter().collect();
    let mut seen: Set<Text> = ALLOCATORS.iter().copied().map(Text::from).collect();
    seen.insert(Text::from("verum_dealloc"));
    while let Some(name) = pending.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let item = if let Some(function) = module.get_function(&name) {
            function.print_to_string()
        } else if let Some(global) = module.get_global(&name) {
            global.print_to_string()
        } else {
            continue;
        };
        let item = item.to_str().expect("IR item");
        text.push_str(item);
        text.push('\n');
        for tail in item.split('@').skip(1) {
            // LLVM prints generated closure names in quotes. This fixture
            // follows ASCII compiler-owned symbols; it does not decode arbitrary
            // escaped user/foreign symbol names from an IR string.
            let name = if let Some(quoted) = tail.strip_prefix('"') {
                let (name, _) = quoted.split_once('"').expect("closed generated symbol");
                assert!(
                    name.chars()
                        .all(|ch| ch.is_ascii_alphanumeric() || "_.$".contains(ch))
                );
                name
            } else {
                tail.split(|ch: char| !ch.is_ascii_alphanumeric() && !"_.$".contains(ch))
                    .next()
                    .unwrap()
            };
            if module.get_function(name).is_some() || module.get_global(name).is_some() {
                pending.push(Text::from(name));
            }
        }
    }
    text
}

fn native(module: &VbcModule, check: impl Fn(&verum_llvm::execution_engine::ExecutionEngine)) {
    native_with_ir(module, |_| {}, check);
}

fn native_with_ir(
    module: &VbcModule,
    check_ir: impl Fn(&str),
    check: impl Fn(&verum_llvm::execution_engine::ExecutionEngine),
) {
    let wire = decoded_wire(module);
    let mut failures = List::<Text>::new();
    for (route, module) in [("source", module), ("wire", &wire)] {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let graph = verum_vbc::mono::module_instantiations(module).expect("exact instantiations");
            let specialized = verum_vbc::mono::monomorphize_minimal(module.clone(), &graph)
                .expect("specialize declared calls");
            let module = &specialized.module;
            Target::initialize_native(&InitializationConfig::default()).expect("native target");
            let context = Context::create();
            let mut lowering = VbcToLlvmLowering::new(
                &context,
                LoweringConfig::debug("signed_elements_native").with_debug_info(false),
            );
            lowering.lower_module(module).unwrap_or_else(|error| {
                for function in &module.functions {
                    if function.has_source_body {
                        eprintln!(
                            "{route} body {:?}: {:?}",
                            module.get_string(function.name),
                            function.instructions
                        );
                    }
                }
                panic!("{route}: native lowering: {error:?}")
            });
            let probe_ir = lowering
                .module()
                .get_function("probe")
                .expect("probe")
                .print_to_string();
            check_ir(probe_ir.to_str().expect("probe IR UTF8"));
            let text = reachable_ir(lowering.module(), "probe");
            if let Ok(directory) = std::env::var("VERUM_T1706_NATIVE_IR_DIR") {
                std::fs::create_dir_all(&directory).expect("IR evidence directory");
                let thread = std::thread::current();
                std::fs::write(
                    std::path::Path::new(&directory).join(format!(
                        "{}-{route}.ll",
                        thread.name().unwrap_or("signed-elements")
                    )),
                    text.as_bytes(),
                )
                .expect("IR evidence");
            }
            let executable = context
                .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                    text.as_bytes(),
                    "signed_elements_native",
                ))
                .expect("reachable IR");
            executable.verify().expect("valid IR");
            // Declared before the engine so it outlives the JIT, but never
            // accepted as storage for a List header or its contents.
            let _execution_context;
            let engine = executable
                .create_jit_execution_engine(OptimizationLevel::None)
                .expect("JIT");
            let executable = engine.module();
            // Catch byte requests before verum_alloc rounds to OS pages or
            // refills an arena. The aligned CBGR body still builds its header.
            for name in ALLOCATORS {
                engine.add_global_mapping(
                    &executable.get_function(name).unwrap(),
                    allocate as *const () as usize,
                );
            }
            engine.add_global_mapping(
                &executable.get_function("verum_dealloc").unwrap(),
                record_deallocation as *const () as usize,
            );
            // Prime the real TLS initializer in isolation. Only this call may
            // consume the single context allocation. Neither a large ordinary
            // array nor a second context during probe can use this allowance.
            if let Some(init) = executable.get_function("get_or_create_context") {
                let ir = init.print_to_string();
                let request = format!("@verum_alloc(i64 {EXECUTION_CONTEXT_BYTES})");
                assert!(
                    ir.to_str().unwrap().contains(&request),
                    "context ABI changed"
                );
                // SAFETY: get_or_create_context has the native ptr() ABI and
                // the backing allocation lives until after the JIT is dropped.
                let pointer = unsafe {
                    let initialize = engine
                        .get_function::<unsafe extern "C" fn() -> *mut u64>("get_or_create_context")
                        .expect("native runtime context initializer");
                    INITIALIZING_CONTEXT.set(true);
                    initialize.call()
                };
                assert!(
                    !INITIALIZING_CONTEXT.replace(false),
                    "expected context allocation"
                );
                _execution_context = ALLOCATIONS.with(|allocations| {
                    let mut allocations = allocations.borrow_mut();
                    assert_eq!(allocations.len(), 1);
                    assert_eq!(allocations[0].1.as_ptr(), pointer.cast_const());
                    allocations.pop().unwrap()
                });
            }
            check(&engine);
        }));
        let deallocations = DEALLOCATIONS.with(|calls| std::mem::take(&mut *calls.borrow_mut()));
        if !deallocations.is_empty() {
            failures.push(
                format!("{route}: fixture does not cover native deallocation: {deallocations:?}")
                    .into(),
            );
        }
        // The engine and its generated globals have been dropped on both the
        // ordinary and panic paths before any owned backing memory is released.
        ALLOCATIONS.with(|allocations| allocations.borrow_mut().clear());
        if let Err(error) = result {
            let message = error
                .downcast_ref::<Text>()
                .map(|value| value.as_str())
                .or_else(|| error.downcast_ref::<&str>().copied())
                .unwrap_or("native control panicked; see route diagnostics");
            failures.push(format!("{route}: {message}").into());
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[derive(Clone, Copy, Debug)]
enum Boundary {
    Local,
    ArrayReturn,
    ListReturn,
}

fn elements(
    prelude: &str,
    element: &str,
    producer: &str,
    first: i64,
    second: i64,
    boundary: Boundary,
) {
    let checks = "(values[0] as Int) + (values[1] as Int) + (values[2] as Int)";
    let text = match boundary {
        Boundary::Local => format!("{prelude} fn probe() -> Int {{ {producer} {checks} }}"),
        Boundary::ArrayReturn => format!(
            "{prelude} fn make() -> [{element}; 3] {{ {producer} values }} fn probe() -> Int {{ let values = make(); {checks} }}"
        ),
        Boundary::ListReturn => format!(
            "{prelude} fn make() -> List<{element}> {{ {producer} values }} fn probe() -> Int {{ let values = make(); {checks} }}"
        ),
    };
    let module = source(&text);
    let packed_return = matches!(boundary, Boundary::ArrayReturn)
        && module
            .functions
            .iter()
            .find(|function| module.get_string(function.name) == Some("make"))
            .and_then(|function| function.instructions.as_deref())
            .and_then(verum_vbc::array_storage::straight_line_array_return)
            .is_some_and(|fact| {
                matches!(
                    fact,
                    verum_vbc::array_storage::ArrayResultFact::Packed { .. }
                )
            });
    native_with_ir(
        &module,
        |ir| {
            if packed_return {
                assert!(
                    !ir.contains("geteu_cv_"),
                    "actual packed result reached an unproved container-header read; JIT withheld\n{ir}"
                );
            }
        },
        |engine| {
            // SAFETY: the actual source declares this zero-argument Int ABI.
            let value = unsafe {
                engine
                    .get_function::<unsafe extern "C" fn() -> i64>("probe")
                    .expect("native probe")
                    .call()
            };
            assert_eq!(value, first + second + 1, "{element} {boundary:?}: {text}");
        },
    );
}

macro_rules! element_case {
    ($name:ident, $element:literal, $first:expr, $second:expr, $boundary:ident) => {
        #[test]
        fn $name() {
            elements(
                "",
                $element,
                &format!(
                    "let values: [{}; 3] = [{}, {}, 1];",
                    $element, $first, $second
                ),
                $first,
                $second,
                Boundary::$boundary,
            );
        }
    };
}

element_case!(native_signed_byte_local, "Int8", -128, -1, Local);
element_case!(
    native_signed_byte_array_return,
    "Int8",
    -128,
    -1,
    ArrayReturn
);
element_case!(native_signed_byte_list_return, "Int8", -128, -1, ListReturn);
element_case!(native_signed_short_local, "Int16", -32768, -1, Local);
element_case!(
    native_signed_short_array_return,
    "Int16",
    -32768,
    -1,
    ArrayReturn
);
element_case!(
    native_signed_short_list_return,
    "Int16",
    -32768,
    -1,
    ListReturn
);
element_case!(
    native_signed_word_local,
    "Int32",
    -2147483648_i64,
    -1,
    Local
);
element_case!(
    native_signed_word_array_return,
    "Int32",
    -2147483648_i64,
    -1,
    ArrayReturn
);
element_case!(
    native_signed_word_list_return,
    "Int32",
    -2147483648_i64,
    -1,
    ListReturn
);
element_case!(native_unsigned_byte_local, "Byte", 128, 255, Local);
element_case!(
    native_unsigned_byte_array_return,
    "Byte",
    128,
    255,
    ArrayReturn
);
element_case!(
    native_unsigned_byte_list_return,
    "Byte",
    128,
    255,
    ListReturn
);
element_case!(native_unsigned_short_local, "UInt16", 32768, 65535, Local);
element_case!(
    native_unsigned_short_array_return,
    "UInt16",
    32768,
    65535,
    ArrayReturn
);
element_case!(
    native_unsigned_short_list_return,
    "UInt16",
    32768,
    65535,
    ListReturn
);
element_case!(
    native_unsigned_word_local,
    "UInt32",
    2147483648_i64,
    4294967295_i64,
    Local
);
element_case!(
    native_unsigned_word_array_return,
    "UInt32",
    2147483648_i64,
    4294967295_i64,
    ArrayReturn
);
element_case!(
    native_unsigned_word_list_return,
    "UInt32",
    2147483648_i64,
    4294967295_i64,
    ListReturn
);

const PACKED_BYTE: &str =
    "let mut values: [Int8; 3] = [0_i8; 3]; values[0] = -128; values[1] = -1; values[2] = 1;";

#[test]
fn replace_distinguishes_a_signed_packed_element_from_a_raw_address() {
    let module = source(
        r#"
        fn exchange(place: &mut Int8, number: Int8) -> Int8 {
            @intrinsic("replace", place, number)
        }
        fn probe() -> Int {
            let mut data: [Int8; 3] = [0_i8; 3];
            data[0] = 23;
            data[1] = -12;
            data[2] = 11;
            let old = exchange(&mut data[1], -37);
            if old == -12 && data[0] == 23 && data[1] == -37 &&
                data[2] == 11 { 1 } else { 0 }
        }
        "#,
    );
    for image in [&module, &decoded_wire(&module)] {
        native(image, |engine| {
            // SAFETY: probe has no arguments and returns a Verum Int.
            let value = unsafe {
                engine
                    .get_function::<unsafe extern "C" fn() -> i64>("probe")
                    .expect("native signed exchange probe")
                    .call()
            };
            assert_eq!(value, 1);
        });
    }
}

#[test]
fn replace_returns_the_old_float_and_writes_only_the_selected_lane() {
    let module = source(
        r#"
        fn exchange(place: &mut Float32, number: Float32) -> Float32 {
            @intrinsic("replace", place, number)
        }
        fn update(xs: &mut [Float32]) -> Float32 {
            exchange(&mut xs[1], -4.5)
        }
        fn probe() -> Int {
            let mut data: [Float32; 3] = [7.5, 3.25, 1.25];
            let old = update(&mut data[..]);
            if old == 3.25 && data[0] == 7.5 && data[1] == -4.5 &&
                data[2] == 1.25 { 1 } else { 0 }
        }
        "#,
    );
    native(&module, |engine| {
        // SAFETY: probe is a zero-argument function returning a Verum Int.
        let value = unsafe {
            engine
                .get_function::<unsafe extern "C" fn() -> i64>("probe")
                .expect("native exchange probe")
                .call()
        };
        assert_eq!(value, 1);
    });
}

#[test]
fn packed_float32_slice_preserves_the_lane_after_a_second_projection() {
    let module = source(
        r#"
        fn update(xs: &mut [Float32]) -> Int {
            let first = xs[0];
            let mut tail = &mut xs[1..3];
            tail[0] = -2.25;
            if first == 3.25 && tail[0] == -2.25 && tail[1] == 9.75 { 1 } else { 0 }
        }
        fn probe() -> Int {
            let mut data: [Float32; 5] = [7.5, 3.25, 4.5, 9.75, 1.25];
            let result = update(&mut data[1..4]);
            if data[0] == 7.5 && data[1] == 3.25 && data[2] == -2.25 &&
               data[3] == 9.75 && data[4] == 1.25 { result } else { -1 }
        }
        "#,
    );
    native(&module, |engine| {
        // SAFETY: probe takes no arguments and returns a Verum Int.
        let value = unsafe {
            engine
                .get_function::<unsafe extern "C" fn() -> i64>("probe")
                .expect("native probe")
                .call()
        };
        assert_eq!(value, 1);
    });
}

#[test]
fn native_slice_method_on_returned_array_uses_the_selected_storage() {
    for producer in [
        "let bytes:[Byte;3]=[6_u8,37_u8,99_u8]; bytes",
        "[6_u8,37_u8,99_u8]",
    ] {
        let program = format!(
            "implement<T> [T] {{ fn head(&self)->T {{ self[0] }} }} \
             fn make()->[Byte;3] {{ {producer} }} \
             fn probe()->Int {{ let bytes=make(); bytes.head() as Int }}"
        );
        let module = source(&program);
        native(&module, |engine| {
            // SAFETY: the source entry has no parameters and returns a Verum Int.
            let value = unsafe { engine.get_function::<unsafe extern "C" fn() -> i64>("probe")
                .expect("native probe").call() };
            assert_eq!(value, 6, "{producer}");
        });
    }
}

#[test]
fn native_actual_packed_byte_local() {
    elements("", "Int8", PACKED_BYTE, -128, -1, Boundary::Local);
}
#[test]
fn native_actual_packed_byte_array_return() {
    elements("", "Int8", PACKED_BYTE, -128, -1, Boundary::ArrayReturn);
}
#[test]
fn native_actual_packed_byte_list_return() {
    elements("", "Int8", PACKED_BYTE, -128, -1, Boundary::ListReturn);
}
#[test]
fn native_packed_signed_alias_array_return() {
    elements(
        "type SignedShort is Int16;",
        "SignedShort",
        "let values: [Int16; 3] = [-32768, -1, 1];",
        -32768,
        -1,
        Boundary::ArrayReturn,
    );
}
#[test]
fn native_packed_signed_alias_list_return() {
    elements(
        "type SignedShort is Int16;",
        "SignedShort",
        "let values: [Int16; 3] = [-32768, -1, 1];",
        -32768,
        -1,
        Boundary::ListReturn,
    );
}
#[test]
fn native_packed_unsigned_alias_array_return() {
    elements(
        "type UnsignedShort is UInt16;",
        "UnsignedShort",
        "let values: [UInt16; 3] = [32768, 65535, 1];",
        32768,
        65535,
        Boundary::ArrayReturn,
    );
}
#[test]
fn native_packed_unsigned_alias_list_return() {
    elements(
        "type UnsignedShort is UInt16;",
        "UnsignedShort",
        "let values: [UInt16; 3] = [32768, 65535, 1];",
        32768,
        65535,
        Boundary::ListReturn,
    );
}

enum ListProducer {
    Direct,
    CapturelessClosure,
}

fn list_payload(text: &str, expected: &[i64]) {
    check_list_payload(text, expected, ListProducer::Direct);
}

fn check_list_payload(text: &str, expected: &[i64], producer: ListProducer) {
    let module = source(text);
    native(&module, |engine| {
        // SAFETY: the actual source declares a zero-argument List-returning
        // function. Inspect only allocations owned by the bounded fixture.
        let pointer = unsafe {
            engine
                .get_function::<unsafe extern "C" fn() -> *const u64>("probe")
                .expect("List probe")
                .call()
        };
        ALLOCATIONS.with(|allocations| {
            let allocations = allocations.borrow();
            let allocations = if matches!(producer, ListProducer::CapturelessClosure) {
                // The owned, captureless closure is created before its body
                // allocates the List. A five-word formation receipt precedes
                // the callable pair and its owner count. Require precisely one
                // release of the original base with the full issued extent.
                const CLOSURE_BYTES: u64 = 5 * verum_common::layout::POINTER_SIZE
                    + verum_codegen::llvm::runtime::RuntimeLowering::CLOSURE_SIZE
                    + verum_common::layout::VALUE_SLOT_SIZE;
                let ((size, owner), live) =
                    allocations.split_first().expect("owned closure allocation");
                assert_eq!(*size, CLOSURE_BYTES);
                DEALLOCATIONS.with(|calls| {
                    let mut calls = calls.borrow_mut();
                    assert_eq!(
                        calls.as_slice(),
                        &[(owner.as_ptr() as usize, CLOSURE_BYTES)]
                    );
                    calls.clear();
                });
                live
            } else {
                allocations.as_slice()
            };
            let header = allocations
                .iter()
                .find(|(_, allocation)| allocation.as_ptr() == pointer)
                .expect("List header must be an owned allocation");
            assert!(header.0 >= verum_common::layout::LIST_OBJECT_SIZE);
            let header = &header.1;
            assert_eq!(
                header[0] as u32,
                verum_vbc::types::TypeId::LIST.0,
                "canonical List storage owner"
            );
            let length = header[verum_common::layout::LIST_LEN_OFFSET as usize / 8] as usize;
            assert_eq!(length, expected.len());
            let data = header[verum_common::layout::LIST_PTR_OFFSET as usize / 8] as *const u64;
            let byte_length = length.checked_mul(8).expect("bounded List payload extent");
            let storage = allocations
                .iter()
                .find_map(|(size, allocation)| {
                    let offset = (data as usize).checked_sub(allocation.as_ptr() as usize)?;
                    let end = offset.checked_add(byte_length)?;
                    if offset % 8 != 0 || end > *size as usize {
                        return None;
                    }
                    Some(&allocation[offset / 8..end / 8])
                })
                .expect("List data must be an aligned in-bounds range of owned backing");
            let actual: List<i64> = storage.iter().map(|word| *word as i64).collect();
            assert_eq!(
                actual.as_slice(),
                expected,
                "native payload before any typed index normalization"
            );
        });
    });
}

#[test]
fn native_packed_signed_byte_list_has_signed_payload() {
    list_payload(
        &format!("fn probe() -> List<Int8> {{ {PACKED_BYTE} values }}"),
        &[-128, -1, 1],
    );
}
#[test]
fn native_packed_signed_short_list_has_signed_payload() {
    list_payload(
        "fn probe() -> List<Int16> { let values: [Int16; 3] = [-32768, -1, 1]; values }",
        &[-32768, -1, 1],
    );
}
#[test]
fn native_packed_signed_word_list_has_signed_payload() {
    list_payload(
        "fn probe() -> List<Int32> { let values: [Int32; 3] = [-2147483648, -1, 1]; values }",
        &[-2147483648, -1, 1],
    );
}
#[test]
fn native_packed_signed_alias_list_has_signed_payload() {
    list_payload(
        "type SignedShort is Int16; fn probe() -> List<SignedShort> { let values: [Int16; 3] = [-32768, -1, 1]; values }",
        &[-32768, -1, 1],
    );
}
#[test]
fn native_packed_unsigned_alias_list_keeps_high_bit_payload() {
    list_payload(
        "type UnsignedShort is UInt16; fn probe() -> List<UnsignedShort> { let values: [UInt16; 3] = [32768, 65535, 1]; values }",
        &[32768, 65535, 1],
    );
}
#[test]
fn native_signed_read_preserves_packed_proof_for_later_list_conversion() {
    list_payload(
        "fn probe() -> List<Int16> { let values: [Int16; 3] = [-32768, -1, 1]; let first = values[0]; values }",
        &[-32768, -1, 1],
    );
}

#[test]
fn native_existing_sext_uses_width_bytes_after_canonical_wide_registers() {
    use verum_vbc::instruction::{ArithSubOpcode, Instruction, Reg};
    use verum_vbc::module::FunctionDescriptor;
    for (bits, value, expected) in [
        (8, 128, -128),
        (16, 65535, -1),
        (32, 2147483648, -2147483648),
    ] {
        let mut module = VbcModule::new("wide_signed_normalization".into());
        let mut function = FunctionDescriptor::new(module.intern_string("probe"));
        let mut operands = List::new().into();
        verum_vbc::encoding::encode_reg(Reg(270), &mut operands);
        verum_vbc::encoding::encode_reg(Reg(257), &mut operands);
        operands.extend([bits, 64]);
        let body = vec![
            Instruction::LoadI {
                dst: Reg(257),
                value,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::SextI.to_byte(),
                operands,
            },
            Instruction::Ret { value: Reg(270) },
        ];
        for instruction in &body {
            verum_vbc::bytecode::encode_instruction(instruction, &mut module.bytecode);
        }
        function.bytecode_length = module.bytecode.len() as u32;
        function.register_count = 271;
        function.return_type = verum_vbc::types::TypeRef::Concrete(verum_vbc::types::TypeId::INT);
        function.instructions = Some(body);
        module.add_function(function);
        native(&module, |engine| {
            // SAFETY: explicit descriptor above declares this zero-argument Int ABI.
            let actual = unsafe {
                engine
                    .get_function::<unsafe extern "C" fn() -> i64>("probe")
                    .expect("wide-register probe")
                    .call()
            };
            assert_eq!(actual, expected, "from_bits={bits}");
        });
    }
}

#[test]
fn native_sext_strictly_refuses_truncated_trailing_and_unsupported_width_operands() {
    const CHILD: &str = "VERUM_T1706_STRICT_SEXT_CHILD";
    const COMPLETED: &str = "T1706 strict SextI controls completed: 16";
    if std::env::var(CHILD).as_deref() != Ok("1") {
        // Default module lowering may retain a stub after a function error.
        // The existing strict contract must be tested in an isolated process,
        // never by changing process-global environment in concurrent tests.
        let output = std::process::Command::new(std::env::current_exe().expect("test executable"))
            .args([
                "--exact",
                "native_sext_strictly_refuses_truncated_trailing_and_unsupported_width_operands",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .env("VERUM_STRICT_CODEGEN", "1")
            .output()
            .expect("strict-codegen child");
        let stdout = Text::from_utf8_lossy(&output.stdout);
        let stderr = Text::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success(),
            "strict-codegen child failed: {stdout}\n{stderr}"
        );
        assert!(
            stdout.lines().iter().any(|line| line == COMPLETED)
                && stdout.contains("test result: ok. 1 passed; 0 failed; 0 ignored;"),
            "strict-codegen child did not complete all selected cases: {stdout}\n{stderr}",
        );
        print!("{stdout}");
        return;
    }
    assert_eq!(std::env::var("VERUM_STRICT_CODEGEN").as_deref(), Ok("1"));
    use verum_vbc::instruction::{ArithSubOpcode, Instruction, Reg};
    use verum_vbc::module::FunctionDescriptor;
    let mut prefix = List::new().into();
    verum_vbc::encoding::encode_reg(Reg(270), &mut prefix);
    verum_vbc::encoding::encode_reg(Reg(257), &mut prefix);
    let mut cases: List<(Text, List<u8>, &str)> = List::new();
    cases.push((
        "truncated destination".into(),
        List::from_iter([0x81]),
        "read_reg_varlen",
    ));
    for (label, widths) in [
        ("missing widths", &[][..]),
        ("missing target", &[16][..]),
        ("trailing operand", &[16, 64, 0][..]),
    ] {
        let mut operands: List<u8> = prefix.iter().copied().collect();
        operands.extend(widths.iter().copied());
        cases.push((
            label.into(),
            operands,
            "SextI requires source and target widths",
        ));
    }
    for widths in [[0, 64], [128, 64], [16, 0], [64, 16]] {
        let mut operands: List<u8> = prefix.iter().copied().collect();
        operands.extend(widths);
        cases.push((
            format!("unsupported widths {widths:?}").into(),
            operands,
            "SextI has unsupported integer widths",
        ));
    }
    let mut completed = 0;
    for (label, operands, expected) in cases {
        let mut module = VbcModule::new("malformed_signed_normalization".into());
        let mut function = FunctionDescriptor::new(module.intern_string("probe"));
        let body = vec![
            Instruction::LoadI {
                dst: Reg(257),
                value: 32768,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::SextI.to_byte(),
                operands: operands.into(),
            },
            Instruction::Ret { value: Reg(270) },
        ];
        for instruction in &body {
            verum_vbc::bytecode::encode_instruction(instruction, &mut module.bytecode);
        }
        function.bytecode_length = module.bytecode.len() as u32;
        function.register_count = 271;
        function.return_type = verum_vbc::types::TypeRef::Concrete(verum_vbc::types::TypeId::INT);
        function.instructions = Some(body);
        module.add_function(function);
        let wire = decoded_wire(&module);
        for (route, module) in [("source instructions", &module), ("decoded wire", &wire)] {
            let context = Context::create();
            let mut lowering = VbcToLlvmLowering::new(
                &context,
                LoweringConfig::debug("invalid_sext").with_debug_info(false),
            );
            let result = lowering.lower_module(module);
            assert!(
                result.is_err(),
                "{label} {route}: malformed instruction was accepted"
            );
            let error = format!("{:?}", result.unwrap_err());
            assert!(
                error.contains(expected),
                "{label} {route}: unrelated refusal {error}"
            );
            completed += 1;
        }
    }
    assert_eq!(completed, 16);
    // Single-threaded libtest prefixes the first line with the test name.
    println!("\n{COMPLETED}");
}

// T1710 shares the exact parsed return forms with the interpreter controls.
#[path = "../../verum_vbc/tests/fixtures/list_return_cleanup.rs"]
#[allow(dead_code)]
mod return_cleanup_fixtures;

macro_rules! native_cleanup_case {
    ($name:ident, $fixture:ident, $expected:expr) => {
        #[test]
        fn $name() {
            list_payload(return_cleanup_fixtures::$fixture, $expected);
        }
    };
}
native_cleanup_case!(
    native_return_cleanup_unsigned,
    BLOCK_UNSIGNED,
    &[32768, 65535, 1]
);
native_cleanup_case!(native_return_cleanup_explicit, EXPLICIT, &[-32768, -1, 1]);
native_cleanup_case!(
    native_return_cleanup_explicit_block,
    EXPLICIT_BLOCK,
    &[-32768, -1, 1]
);
native_cleanup_case!(
    native_return_cleanup_expression_body,
    EXPRESSION_BODY,
    &[-32768, -1, 1]
);
native_cleanup_case!(
    native_return_cleanup_nested_tail,
    NESTED_TAIL,
    &[-32768, -1, 1]
);
native_cleanup_case!(native_return_cleanup_branch, BRANCH_TAIL, &[-32768, -1, 1]);
#[test]
fn native_return_cleanup_list_closure() {
    check_list_payload(
        return_cleanup_fixtures::LIST_CLOSURE,
        &[-32768, -1, 1],
        ListProducer::CapturelessClosure,
    );
}
#[test]
fn native_indirect_array_result_refuses_unproved_storage() {
    assert_unknown_array_storage(return_cleanup_fixtures::ARRAY_CLOSURE, "GetE");
}

#[test]
fn native_indirect_array_view_refuses_unproved_storage() {
    assert_unknown_array_storage(r#"
        implement<T> [T] { fn head(&self)->T { self[0] } }
        fn probe()->Int {
            let create = || -> [Byte;3] { let bytes:[Byte;3]=[6_u8,37_u8,99_u8]; bytes };
            let bytes=create();
            bytes.head() as Int
        }
    "#, "RefSlice");
}

fn assert_unknown_array_storage(program: &str, instruction: &str) {
    let module = source(program);
    let wire = decoded_wire(&module);
    for (route, module) in [("source", &module), ("wire", &wire)] {
        Target::initialize_native(&InitializationConfig::default()).expect("native target");
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("indirect_array_refusal").with_debug_info(false),
        );
        let error = lowering
            .lower_module(module)
            .expect_err("unproved indirect array storage");
        assert!(
            matches!(error,
            verum_codegen::llvm::LlvmLoweringError::UnprovenArrayStorage(ref detail)
                if detail.contains(instruction) && detail.contains("no selected array storage")
                    && detail.contains("probe")),
            "{route}: unrelated refusal: {error:?}"
        );
    }
}
