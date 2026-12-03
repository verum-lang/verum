//! Directional copies accept physical host buffers and Verum bridge allocations.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    Value, VbcModule,
    bytecode::decode_instruction,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    instruction::{GpuSubOpcode, Instruction},
    interpreter::{Interpreter, InterpreterError},
    serialize::serialize_module,
};

fn images() -> [VbcModule; 2] {
    let source = r#"
        fn host(size: Int) -> Int { @intrinsic("cbgr_allocate", size, 8) }
        fn free_host(ptr: Int) { @intrinsic("cbgr_deallocate", ptr); }
        fn device(size: Int) -> Int { @vbc(GPU_MALLOC, size, 0) }
        fn free_device(ptr: Int) { @vbc(GPU_FREE, ptr); }
        fn upload(dst: Int, src: Int, bytes: Int) -> Int { @vbc(GPU_MEMCPY_H2D, dst, src, bytes) }
        fn download(dst: Int, src: Int, bytes: Int) -> Int { @vbc(GPU_MEMCPY_D2H, dst, src, bytes) }
        fn upload_async(dst: Int, src: Int, bytes: Int) -> Int { @vbc(GPU_MEMCPY_ASYNC, dst, src, bytes, 0) }
        fn download_async(dst: Int, src: Int, bytes: Int) -> Int { @vbc(GPU_MEMCPY_ASYNC, dst, src, bytes, 0) }
        fn copy_device(dst: Int, src: Int, bytes: Int) -> Int { @vbc(GPU_MEMCPY_D2D, dst, src, bytes) }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("transfers"));
    let mut module = compiler.compile_module(&ast).unwrap();
    // These two wire instructions have no separate declaration in the source
    // registry. Use the identical registered async envelope and its stream slot.
    for (name, operation) in [
        ("upload_async", GpuSubOpcode::MemcpyAsyncH2D),
        ("download_async", GpuSubOpcode::MemcpyAsyncD2H),
    ] {
        let id = module
            .find_function_by_name(&format!("transfers.{name}"))
            .unwrap();
        let function = module.get_function(id).unwrap();
        let start = function.bytecode_offset as usize;
        let end = start + function.bytecode_length as usize;
        let mut pc = start;
        let mut found = false;
        while pc < end {
            let at = pc;
            if let Instruction::GpuExtended { sub_op, .. } =
                decode_instruction(&module.bytecode, &mut pc).unwrap()
            {
                assert_eq!(sub_op, GpuSubOpcode::MemcpyAsync.to_byte());
                module.bytecode[at + 1] = operation.to_byte();
                found = true;
            }
        }
        assert!(found, "{name} contains a directional copy");
    }
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    [module, wire]
}

fn call(vm: &mut Interpreter, name: &str, args: &[Value]) -> Result<Value, InterpreterError> {
    let function = vm
        .module()
        .find_function_by_name(&format!("transfers.{name}"))
        .unwrap();
    vm.execute_function_with_args(function, args)
}

fn offset(base: Value, bytes: i64) -> Value {
    Value::from_i64(base.as_integer_compatible() + bytes)
}

#[test]
fn sync_and_stream_copies_transfer_real_interior_bytes() {
    for module in images() {
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        let eight = Value::from_i64(8);
        let host = call(&mut vm, "host", &[eight]).unwrap();
        let first = call(&mut vm, "device", &[eight]).unwrap();
        let second = call(&mut vm, "device", &[eight]).unwrap();
        assert!(host.is_int() && first.is_regular_ptr() && second.is_regular_ptr());
        let mut input = [0x17_u8, 0x9a, 0xf3];
        let mut output = [0xab_u8; 5];
        let bytes = Value::from_i64(3);
        call(
            &mut vm,
            "upload",
            &[offset(first, 1), Value::from_ptr(input.as_mut_ptr()), bytes],
        )
        .unwrap();
        call(
            &mut vm,
            "download_async",
            &[offset(host, 2), offset(first, 1), bytes],
        )
        .unwrap();
        call(
            &mut vm,
            "upload_async",
            &[offset(second, 4), offset(host, 2), bytes],
        )
        .unwrap();
        call(
            &mut vm,
            "copy_device",
            &[offset(second, 5), offset(second, 4), bytes],
        )
        .unwrap();
        call(
            &mut vm,
            "download",
            &[
                Value::from_ptr(output[1..].as_mut_ptr()),
                offset(second, 5),
                bytes,
            ],
        )
        .unwrap();
        assert_eq!(output, [0xab, 0x17, 0x9a, 0xf3, 0xab]);
        call(&mut vm, "free_device", &[second]).unwrap();
        call(&mut vm, "free_device", &[first]).unwrap();
        call(&mut vm, "free_host", &[host]).unwrap();
    }
}

#[test]
fn nonempty_copies_check_tracked_ranges_and_zero_length_reads_nothing() {
    for module in images() {
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        let zero = Value::from_i64(0);
        assert_eq!(
            call(&mut vm, "upload", &[zero, zero, zero])
                .unwrap()
                .try_as_i64(),
            Some(0)
        );
        let host = call(&mut vm, "host", &[Value::from_i64(4)]).unwrap();
        let device = call(&mut vm, "device", &[Value::from_i64(4)]).unwrap();
        let two = Value::from_i64(2);
        for (name, args) in [
            ("upload", [device, offset(host, 3), two]),
            ("download", [host, offset(device, 3), two]),
            ("upload_async", [offset(device, 3), host, two]),
            ("download_async", [offset(host, 3), device, two]),
            ("copy_device", [device, device, Value::from_i64(-1)]),
        ] {
            assert!(
                matches!(
                    call(&mut vm, name, &args),
                    Err(InterpreterError::InvalidOperand { .. })
                ),
                "{name}"
            );
        }
        call(&mut vm, "free_device", &[device]).unwrap();
        call(&mut vm, "free_host", &[host]).unwrap();
    }
}
