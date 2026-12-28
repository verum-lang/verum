//! Check the actual lowered C wrappers and native result storage.
#![cfg(feature = "jit")]

#[path = "support/native_symbols.rs"]
mod native_symbols;

#[path = "mlir_jit_abi/vbc.rs"]
mod vbc;

use std::fs;
use verum_codegen::mlir::{
    MlirContext, PassConfig, PassPipeline,
    jit::{JitConfig, JitEngine},
};
use verum_llvm::memory_buffer::MemoryBuffer;
use verum_mlir::ir::{Module, operation::OperationLike};

fn engine(cache: bool) -> JitEngine {
    let owner = MlirContext::new().unwrap();
    let mut ir = r#"
module {
    func.func @subtract(%x: i32, %y: i32) -> i32 attributes { llvm.emit_c_interface } {
        %r = arith.subi %x, %y : i32
        return %r : i32
    }
    func.func @answer() -> i64 attributes { llvm.emit_c_interface } {
        %r = arith.constant 42 : i64
        return %r : i64
    }
    func.func @empty() attributes { llvm.emit_c_interface } { return }
    func.func @hidden() { return }
"#
    .to_owned();
    for (name, ty) in [
        ("one", "i1"),
        ("byte", "i8"),
        ("half", "i16"),
        ("whole", "i32"),
        ("wide", "i64"),
        ("single", "f32"),
        ("double", "f64"),
        ("address", "!llvm.ptr"),
    ] {
        ir.push_str(&format!("func.func @{name}(%x: {ty}) -> {ty} attributes {{ llvm.emit_c_interface }} {{ return %x : {ty} }}\n"));
    }
    ir.push('}');
    let mut module = Module::parse(owner.context(), &ir).unwrap();
    let config = PassConfig {
        verify_after_each_pass: true,
        ..PassConfig::no_opt()
    };
    PassPipeline::new(owner.context(), config)
        .run(&mut module)
        .unwrap();
    assert!(module.as_operation().verify());
    JitEngine::new(&module, JitConfig::new().enable_object_cache(cache)).unwrap()
}

#[test]
fn result_follows_inputs_and_void_takes_no_result() {
    let jit = engine(false);
    let args = [19, 7];
    assert_eq!(jit.call_i32("subtract", &args).unwrap(), 12);
    assert_eq!(args, [19, 7]);
    assert_eq!(jit.call::<_, i32>("subtract", (3i32, 14i32)).unwrap(), -11);
    assert_eq!(jit.call_i64("answer", &[]).unwrap(), 42);
    jit.call_void_safe("empty", ()).unwrap();
    let (mut x, mut y, mut out) = (-42i32, 9i32, 777i32);
    let mut slots = [&mut x, &mut y, &mut out].map(|p| std::ptr::from_mut(p).cast());
    // SAFETY: two i32 inputs followed by one distinct writable i32 output.
    unsafe {
        jit.invoke_packed("subtract", &mut slots).unwrap();
    }
    assert_eq!((x, y, out), (-42, 9, -51));
}

#[test]
fn every_supported_scalar_round_trips_without_bit_loss() {
    let jit = engine(false);
    macro_rules! same {
        ($name:literal, $value:expr) => {{
            let before = $value;
            let after = jit.call($name, (before,)).unwrap();
            fn assert_same<T: std::fmt::Debug + PartialEq>(x: T, y: T) {
                assert_eq!(x, y);
            }
            assert_same(before, after);
        }};
    }
    same!("one", false);
    same!("one", true);
    same!("byte", i8::MIN);
    same!("byte", u8::MAX);
    same!("half", i16::MIN);
    same!("half", u16::MAX);
    same!("whole", i32::MIN);
    same!("whole", u32::MAX);
    same!("wide", i64::MIN);
    same!("wide", u64::MAX);
    #[cfg(target_pointer_width = "64")]
    {
        same!("wide", isize::MIN);
        same!("wide", usize::MAX);
    }
    #[cfg(target_pointer_width = "32")]
    {
        same!("whole", isize::MIN);
        same!("whole", usize::MAX);
    }
    same!("single", -0.125f32);
    assert_eq!(
        jit.call_f64("double", &[-0.0]).unwrap().to_bits(),
        (-0.0f64).to_bits()
    );
    let mut target = 1234u64;
    let pointer = std::ptr::from_mut(&mut target).cast::<()>();
    same!("address", pointer.cast_const());
    // SAFETY: the lowered function returns its single pointer argument unchanged.
    unsafe {
        assert_eq!(jit.call_ptr("address", &[pointer]).unwrap(), pointer);
        assert!(
            jit.call_ptr("address", &[std::ptr::null_mut()])
                .unwrap()
                .is_null()
        );
    }
    assert_eq!(target, 1234);
}

#[test]
fn incompatible_signatures_are_rejected_before_invocation() {
    let jit = engine(false);
    assert!(jit.call_i64("subtract", &[1, 2]).is_err());
    assert!(jit.call_i32("subtract", &[1]).is_err());
    assert!(jit.call_i32("subtract", &[1, 2, 3]).is_err());
    assert!(jit.call::<_, f64>("wide", (0.0f64,)).is_err());
    assert!(jit.call::<_, i64>("double", (1i64,)).is_err());
    assert!(jit.call::<_, i32>("subtract", (1.0f32, 2i32)).is_err());
    assert!(jit.call::<_, u8>("one", (true,)).is_err());
    assert!(jit.call_i64("empty", &[]).is_err());
    assert!(jit.call_void_safe("answer", ()).is_err());
    assert!(jit.call_void_safe("hidden", ()).is_err());
    assert!(jit.call_void_safe("missing", ()).is_err());
    assert!(jit.call_void_safe("empty\0suffix", ()).is_err());
    assert_eq!(jit.stats().summary().errors, 12);
    assert_eq!(jit.stats().summary().invocations, 0);
    assert_eq!(jit.call_i32("subtract", &[2, 5]).unwrap(), -3);
    assert_eq!(jit.stats().summary().invocations, 1);
}

#[test]
fn cache_dump_requires_a_real_object_and_a_writable_destination() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("result.o");
    fs::write(&path, b"previous").unwrap();
    assert!(engine(false).dump_to_object_file(&path).is_err());
    assert_eq!(fs::read(&path).unwrap(), b"previous");
    let jit = engine(true);
    assert!(jit.dump_to_object_file(temp.path()).is_err());
    assert!(
        jit.dump_to_object_file(temp.path().join("missing/module.o"))
            .is_err()
    );
    jit.dump_to_object_file(&path).unwrap();
    let bytes = fs::read(&path).unwrap();
    let object = MemoryBuffer::create_from_memory_range_copy(&bytes, "result.o")
        .create_object_file()
        .unwrap();
    assert!(object.has_native_text().unwrap());
    native_symbols::checked_imports(&object, &["answer", "subtract"]);
}
