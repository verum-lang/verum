//! Regression tests for T5723: `verum_tensor_free` must pass
//! `count * native_tensor_element_bytes(dtype)` to `verum_dealloc` (16 bytes/element
//! for Complex128, 8 bytes/element for all other native word dtypes), matching
//! `verum_tensor_new` and `verum_tensor_from_data` across every dtype and edge case.

use std::sync::Mutex;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_common::{List, Map, Set, Text};
use verum_llvm::{
    OptimizationLevel,
    context::Context,
    memory_buffer::MemoryBuffer,
    targets::{InitializationConfig, Target},
    values::AnyValue,
};
use verum_vbc::{VbcModule, dtype::DType};

#[derive(Default)]
struct AllocTracker {
    live: Map<usize, (u64, Vec<u8>)>,
    alloc_sizes: List<u64>,
    dealloc_sizes: List<u64>,
    mismatches: List<Text>,
}

static TRACKER: Mutex<Option<AllocTracker>> = Mutex::new(None);

fn with_tracker<R>(f: impl FnOnce(&mut AllocTracker) -> R) -> R {
    let mut guard = TRACKER.lock().unwrap();
    let tracker = guard.get_or_insert_with(AllocTracker::default);
    f(tracker)
}

fn reset_tracker() {
    let mut guard = TRACKER.lock().unwrap();
    *guard = Some(AllocTracker::default());
}

extern "C" fn mock_verum_alloc(size: u64) -> *mut u8 {
    let alloc_len = (size as usize).max(1);
    let mut buf = vec![0xCDu8; alloc_len];
    let ptr = buf.as_mut_ptr();
    with_tracker(|t| {
        t.alloc_sizes.push(size);
        t.live.insert(ptr as usize, (size, buf));
    });
    ptr
}

extern "C" fn mock_verum_dealloc(ptr: *mut u8, size: u64) {
    with_tracker(|t| {
        t.dealloc_sizes.push(size);
        match t.live.remove(&(ptr as usize)) {
            Some((issued, _)) => {
                if issued != size {
                    t.mismatches.push(Text::from(format!(
                        "size mismatch for {ptr:?}: allocated {issued} bytes, deallocated {size} bytes"
                    )));
                }
            }
            None => {
                t.mismatches.push(Text::from(format!(
                    "dealloc of unknown or already-freed pointer {ptr:?} with size {size}"
                )));
            }
        }
    });
}

extern "C" fn mock_verum_panic(_msg: *const u8, _len: u64, _file: *const u8, _line: u32) {
    panic!("unexpected verum_panic in tensor_free_element_width test");
}

const TENSOR_HEADER_SIZE: u64 = 160;
const OFF_DATA: usize = 144;

const ALL_DTYPES: [DType; 15] = [
    DType::F32,
    DType::F64,
    DType::F16,
    DType::BF16,
    DType::I64,
    DType::I32,
    DType::I16,
    DType::I8,
    DType::U64,
    DType::U32,
    DType::U16,
    DType::U8,
    DType::Bool,
    DType::Complex64,
    DType::Complex128,
];

fn expected_element_bytes(dtype: DType) -> u64 {
    if dtype == DType::Complex128 { 16 } else { 8 }
}

fn extract_tensor_ir(full: &verum_llvm::module::Module<'_>, roots: &[&str]) -> Text {
    let mut ir = Text::new();
    for line in full.print_to_string().to_str().unwrap().lines() {
        if line.starts_with("target ") || line.starts_with("attributes #") {
            ir.push_str(line);
            ir.push('\n');
        }
    }
    ir.push_str(
        "declare ptr @verum_alloc(i64)\n\
         declare void @verum_dealloc(ptr, i64)\n\
         declare void @verum_panic(ptr, i64, ptr, i32)\n",
    );
    let mut seen: Set<Text> = [
        Text::from("verum_alloc"),
        Text::from("verum_dealloc"),
        Text::from("verum_panic"),
    ]
    .into_iter()
    .collect();
    let mut pending: List<Text> = roots.iter().map(|&r| Text::from(r)).collect();
    while let Some(name) = pending.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let item = if let Some(f) = full.get_function(&name) {
            f.print_to_string()
        } else if let Some(g) = full.get_global(&name) {
            g.print_to_string()
        } else {
            continue;
        };
        let text = item.to_str().unwrap();
        ir.push_str(text);
        ir.push('\n');
        for tail in text.split('@').skip(1) {
            let sym = tail
                .split(|ch: char| !ch.is_ascii_alphanumeric() && !"_.$".contains(ch))
                .next()
                .unwrap();
            if full.get_function(sym).is_some() || full.get_global(sym).is_some() {
                pending.push(Text::from(sym));
            }
        }
    }
    ir
}

#[test]
fn t5723_tensor_free_ir_computes_dtype_element_width() {
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("t5723_ir").with_debug_info(false),
    );
    lowering
        .lower_module(&VbcModule::new("t5723_ir".into()))
        .expect("runtime lowering");
    let module = lowering.module();

    let free_ir = module
        .get_function("verum_tensor_free")
        .expect("verum_tensor_free")
        .print_to_string()
        .to_string();
    assert!(
        free_ir.contains("icmp eq i64") && free_ir.contains(", 14")
            && free_ir.contains("select i1") && free_ir.contains("i64 16, i64 8"),
        "verum_tensor_free must derive element byte width from stored OFF_DTYPE:\n{free_ir}"
    );
    assert!(
        !free_ir.contains("mul i64 %retired_elements, 8"),
        "verum_tensor_free must not hardcode count * 8:\n{free_ir}"
    );
}

#[test]
fn t5723_tensor_alloc_and_free_match_exact_byte_extent_across_all_dtypes() {
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::release("t5723_exec").with_debug_info(false),
    );
    lowering
        .lower_module(&VbcModule::new("t5723_exec".into()))
        .expect("runtime lowering");
    let full = lowering.module();
    let ir = extract_tensor_ir(
        full,
        &[
            "verum_tensor_new",
            "verum_tensor_from_data",
            "verum_tensor_free",
            "verum_tensor_pack_complex128",
            "verum_tensor_unpack_complex128",
            "verum_tensor_storage_generation",
            "verum_tensor_storage_bytes",
            "verum_tensor_storage_owners",
        ],
    );

    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let executable = context
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(),
            "t5723_exec",
        ))
        .expect("parse tensor IR");
    executable.verify().expect("valid tensor IR");

    let engine = executable
        .create_jit_execution_engine(OptimizationLevel::Default)
        .expect("O2 JIT");
    let executable = engine.module();
    engine.add_global_mapping(
        &executable.get_function("verum_alloc").unwrap(),
        mock_verum_alloc as *const () as usize,
    );
    engine.add_global_mapping(
        &executable.get_function("verum_dealloc").unwrap(),
        mock_verum_dealloc as *const () as usize,
    );
    if let Some(panic_fn) = executable.get_function("verum_panic") {
        engine.add_global_mapping(&panic_fn, mock_verum_panic as *const () as usize);
    }

    // SAFETY: exact C ABI emitted by TensorIR for verum_tensor_new,
    // verum_tensor_from_data, verum_tensor_free, storage queries and complex pack/unpack.
    unsafe {
        let tensor_new = engine
            .get_function::<unsafe extern "C" fn(i64, i64, i64) -> i64>("verum_tensor_new")
            .unwrap();
        let tensor_from_data = engine
            .get_function::<unsafe extern "C" fn(i64, i64, i64, i64) -> i64>("verum_tensor_from_data")
            .unwrap();
        let tensor_free = engine
            .get_function::<unsafe extern "C" fn(i64)>("verum_tensor_free")
            .unwrap();
        type Query = unsafe extern "C" fn(i64, i64) -> i64;
        let generation = engine.get_function::<Query>("verum_tensor_storage_generation").unwrap();
        let bytes = engine.get_function::<Query>("verum_tensor_storage_bytes").unwrap();
        let owners = engine.get_function::<Query>("verum_tensor_storage_owners").unwrap();
        let mut issued = Set::new();

        // 1. Every one of the 15 DType variants: verify exact header + data byte balance.
        for dtype in ALL_DTYPES {
            for shape in [&[3i64][..], &[2i64, 5][..]] {
                reset_tracker();
                let numel: u64 = shape.iter().map(|&d| d as u64).product();
                let expected_data = numel * expected_element_bytes(dtype);
                let handle = tensor_new.call(
                    shape.len() as i64,
                    shape.as_ptr() as i64,
                    dtype as i64,
                );
                assert_ne!(handle, 0, "{dtype:?} {shape:?}: allocation failed");
                let identity = generation.call(handle, 0);
                assert!(identity > 0 && issued.insert(identity));
                assert_eq!(bytes.call(handle, 0), expected_data as i64);
                assert_eq!(owners.call(handle, 0), 1);
                assert_eq!(generation.call(handle, 0), identity);
                tensor_free.call(handle);
                with_tracker(|t| {
                    assert!(t.mismatches.is_empty(), "{dtype:?} {shape:?}: {:?}", t.mismatches);
                    assert!(t.live.is_empty(), "{dtype:?} {shape:?}: leaked {:?}", t.live.keys().collect::<Vec<_>>());
                    assert_eq!(t.alloc_sizes.as_slice(), &[TENSOR_HEADER_SIZE, expected_data], "{dtype:?} {shape:?}");
                    assert_eq!(t.dealloc_sizes.as_slice(), &[expected_data, TENSOR_HEADER_SIZE], "{dtype:?} {shape:?}");
                });
            }
        }

        // 2. Complex128 across small (48B), 4 KiB freelist boundary (4096B / 4112B),
        //    large (>4 KiB: 8192B), and 3-D shapes, plus F32 large (>4 KiB).
        for (dtype, shape) in [
            (DType::Complex128, &[3i64][..]),
            (DType::Complex128, &[256i64][..]),
            (DType::Complex128, &[257i64][..]),
            (DType::Complex128, &[512i64][..]),
            (DType::Complex128, &[2i64, 3, 4][..]),
            (DType::F32, &[512i64][..]),
            (DType::F32, &[513i64][..]),
        ] {
            reset_tracker();
            let numel: u64 = shape.iter().map(|&d| d as u64).product();
            let expected_data = numel * expected_element_bytes(dtype);
            let handle = tensor_new.call(shape.len() as i64, shape.as_ptr() as i64, dtype as i64);
            assert_ne!(handle, 0);
            tensor_free.call(handle);
            with_tracker(|t| {
                assert!(t.mismatches.is_empty(), "{dtype:?} {shape:?}: {:?}", t.mismatches);
                assert!(t.live.is_empty(), "{dtype:?} {shape:?}: leaked allocations");
                assert_eq!(t.alloc_sizes.as_slice(), &[TENSOR_HEADER_SIZE, expected_data]);
                assert_eq!(t.dealloc_sizes.as_slice(), &[expected_data, TENSOR_HEADER_SIZE]);
            });
        }

        // 3. verum_tensor_from_data with Complex128 and F32: copies both Complex128 lanes
        //    and deallocates the exact byte extent.
        {
            reset_tracker();
            let shape = [3i64];
            let src_complex: [u64; 6] = [
                1.5f64.to_bits(),
                (-2.25f64).to_bits(),
                3.75f64.to_bits(),
                4.5f64.to_bits(),
                (-5.0f64).to_bits(),
                6.125f64.to_bits(),
            ];
            let handle = tensor_from_data.call(
                1,
                shape.as_ptr() as i64,
                src_complex.as_ptr() as i64,
                DType::Complex128 as i64,
            );
            assert_ne!(handle, 0);
            // Verify OFF_DATA (offset 144 in header) copied all 48 bytes (both lanes).
            let data_ptr = *((handle as usize + OFF_DATA) as *const *const u64);
            let copied = std::slice::from_raw_parts(data_ptr, 6);
            assert_eq!(copied, &src_complex);
            tensor_free.call(handle);
            with_tracker(|t| {
                assert!(t.mismatches.is_empty(), "from_data Complex128: {:?}", t.mismatches);
                assert!(t.live.is_empty());
                assert_eq!(t.alloc_sizes.as_slice(), &[TENSOR_HEADER_SIZE, 48]);
                assert_eq!(t.dealloc_sizes.as_slice(), &[48, TENSOR_HEADER_SIZE]);
            });
        }
        {
            reset_tracker();
            let shape = [4i64];
            let src_f32_words: [u64; 4] = [1, 2, 3, 4];
            let handle = tensor_from_data.call(
                1,
                shape.as_ptr() as i64,
                src_f32_words.as_ptr() as i64,
                DType::F32 as i64,
            );
            assert_ne!(handle, 0);
            tensor_free.call(handle);
            with_tracker(|t| {
                assert!(t.mismatches.is_empty(), "from_data F32: {:?}", t.mismatches);
                assert!(t.live.is_empty());
                assert_eq!(t.alloc_sizes.as_slice(), &[TENSOR_HEADER_SIZE, 32]);
                assert_eq!(t.dealloc_sizes.as_slice(), &[32, TENSOR_HEADER_SIZE]);
            });
        }

        // 4. Pack/unpack round-trip: F64 [3, 2] (48B) -> Complex128 [3] (48B) -> F64 [3, 2] (48B).
        if executable.get_function("verum_tensor_pack_complex128").is_some()
            && executable.get_function("verum_tensor_unpack_complex128").is_some()
        {
            let pack = engine
                .get_function::<unsafe extern "C" fn(i64) -> i64>("verum_tensor_pack_complex128")
                .unwrap();
            let unpack = engine
                .get_function::<unsafe extern "C" fn(i64) -> i64>("verum_tensor_unpack_complex128")
                .unwrap();
            reset_tracker();
            let shape = [3i64, 2];
            let f64_t = tensor_new.call(2, shape.as_ptr() as i64, DType::F64 as i64);
            let c128_t = pack.call(f64_t);
            let roundtrip = unpack.call(c128_t);
            assert_ne!(f64_t, 0);
            assert_ne!(c128_t, 0);
            assert_ne!(roundtrip, 0);
            tensor_free.call(roundtrip);
            tensor_free.call(c128_t);
            tensor_free.call(f64_t);
            with_tracker(|t| {
                assert!(t.mismatches.is_empty(), "pack/unpack: {:?}", t.mismatches);
                assert!(t.live.is_empty(), "pack/unpack leaked allocations");
            });
        }

        // 5. Edge cases / negative controls:
        //    (a) Empty Complex128 tensor: header only, no data buffer allocated or freed.
        {
            reset_tracker();
            let shape = [0i64, 4];
            let handle = tensor_new.call(2, shape.as_ptr() as i64, DType::Complex128 as i64);
            assert_ne!(handle, 0);
            assert!(issued.insert(generation.call(handle, 0)));
            assert_eq!(bytes.call(handle, 0), 0);
            assert_eq!(owners.call(handle, 0), 0);
            tensor_free.call(handle);
            with_tracker(|t| {
                assert!(t.mismatches.is_empty(), "empty tensor: {:?}", t.mismatches);
                assert!(t.live.is_empty());
                assert_eq!(t.alloc_sizes.as_slice(), &[TENSOR_HEADER_SIZE]);
                assert_eq!(t.dealloc_sizes.as_slice(), &[TENSOR_HEADER_SIZE]);
            });
        }

        //    (b) Null handle free: no-op, zero allocator traffic.
        {
            reset_tracker();
            tensor_free.call(0);
            with_tracker(|t| {
                assert!(t.mismatches.is_empty());
                assert!(t.alloc_sizes.is_empty());
                assert!(t.dealloc_sizes.is_empty());
            });
        }

        //    (c) High-bit dtype word ((0xAB << 8) | Complex128): new/from_data/free all
        //        normalize to stored u8 dtype and agree on 16 bytes/element.
        {
            reset_tracker();
            let shape = [5i64];
            let noisy_dtype = (0xABi64 << 8) | (DType::Complex128 as i64);
            let handle = tensor_new.call(1, shape.as_ptr() as i64, noisy_dtype);
            assert_ne!(handle, 0);
            tensor_free.call(handle);
            with_tracker(|t| {
                assert!(t.mismatches.is_empty(), "high-bit dtype: {:?}", t.mismatches);
                assert!(t.live.is_empty());
                assert_eq!(t.alloc_sizes.as_slice(), &[TENSOR_HEADER_SIZE, 80]);
                assert_eq!(t.dealloc_sizes.as_slice(), &[80, TENSOR_HEADER_SIZE]);
            });
        }
    }

    reset_tracker();
}
