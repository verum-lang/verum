//! T1057: execute the native range factories and consume their owned tensors.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, jit};
use verum_llvm::context::Context;
use verum_vbc::{VbcModule, dtype::DType};

#[test]
fn native_ranges_preserve_double_precision_and_rank_one_geometry() {
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::release("tensor_ranges").with_debug_info(false),
    );
    lowering
        .lower_module(&VbcModule::new("tensor_ranges".into()))
        .expect("lower native tensor runtime");

    let word = context.i64_type();
    let double = context.f64_type();
    let geometry = word.fn_type(&[word.into(); 2], false);
    let entries = [
        (
            "verum_tensor_arange",
            word.fn_type(&[double.into(); 3], false),
        ),
        (
            "verum_tensor_linspace",
            word.fn_type(&[double.into(), double.into(), word.into()], false),
        ),
        ("verum_tensor_storage_rank", geometry),
        ("verum_tensor_storage_dtype", geometry),
        ("verum_tensor_storage_extent", geometry),
        ("verum_tensor_storage_stride", geometry),
        (
            "verum_tensor_get_scalar",
            double.fn_type(&[word.into(); 2], false),
        ),
        (
            "verum_tensor_free",
            context.void_type().fn_type(&[word.into()], false),
        ),
    ];
    let engine = jit::prepare(lowering.into_module(), &entries).expect("native range JIT");

    // SAFETY: prepare verified each C ABI and its definition. Each non-null
    // factory result owns one tensor. Only axis zero and in-bounds elements
    // are read before releasing that owner once through the same JIT image.
    unsafe {
        let arange = engine
            .get_function::<unsafe extern "C" fn(f64, f64, f64) -> i64>("verum_tensor_arange")
            .unwrap();
        let linspace = engine
            .get_function::<unsafe extern "C" fn(f64, f64, i64) -> i64>("verum_tensor_linspace")
            .unwrap();
        type Geometry = unsafe extern "C" fn(i64, i64) -> i64;
        let rank = engine
            .get_function::<Geometry>("verum_tensor_storage_rank")
            .unwrap();
        let dtype = engine
            .get_function::<Geometry>("verum_tensor_storage_dtype")
            .unwrap();
        let extent = engine
            .get_function::<Geometry>("verum_tensor_storage_extent")
            .unwrap();
        let stride = engine
            .get_function::<Geometry>("verum_tensor_storage_stride")
            .unwrap();
        let scalar = engine
            .get_function::<unsafe extern "C" fn(i64, i64) -> f64>("verum_tensor_get_scalar")
            .unwrap();
        let free = engine
            .get_function::<unsafe extern "C" fn(i64)>("verum_tensor_free")
            .unwrap();

        let check = |handle: i64, expected: &[f64]| {
            assert_ne!(handle, 0, "no storage for {expected:?}");
            assert_eq!(rank.call(handle, 0), 1);
            assert_eq!(dtype.call(handle, 0), DType::F64 as i64);
            assert_eq!(extent.call(handle, 0), expected.len() as i64);
            assert_eq!(stride.call(handle, 0), 1);
            for (index, &value) in expected.iter().enumerate() {
                assert_eq!(
                    scalar.call(handle, index as i64),
                    value,
                    "element {index} of {expected:?}"
                );
            }
            free.call(handle);
        };

        // All values are exact binary fractions. This offset survives f64
        // arithmetic but would be lost through an intermediate f32 lane.
        let delta = 1.0 / 4_294_967_296.0;
        check(
            arange.call(-0.75 + delta, 1.0, 0.5),
            &[-0.75 + delta, -0.25 + delta, 0.25 + delta, 0.75 + delta],
        );
        check(arange.call(1.75, -0.25, -0.5), &[1.75, 1.25, 0.75, 0.25]);
        check(arange.call(2.125, 2.25, 0.5), &[2.125]);
        check(
            linspace.call(-0.25, 0.75, 5),
            &[-0.25, 0.0, 0.25, 0.5, 0.75],
        );
        check(linspace.call(1.5, -0.5, 3), &[1.5, 0.5, -0.5]);
        check(linspace.call(3.125 + delta, -9.0, 1), &[3.125 + delta]);
    }
}
