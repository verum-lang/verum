//! Keep the raw address wrappers and their first-class calls on one checked
//! operation after an archive round trip. No synthetic intrinsic aliases.
#![cfg(feature = "codegen")]
#[path = "support/stdlib_client.rs"]
mod stdlib_client;
use verum_vbc::{
    Instruction, Value, bytecode::decode_instructions, deserialize::deserialize_module_validated,
    instruction::SystemSubOpcode as Op, interpreter::Interpreter, serialize::serialize_module,
};

#[test]
fn raw_stdlib_operations_return_the_address_and_use_one_span_per_call() {
    let image = stdlib_client::module(
        "intrinsics/runtime/mem_raw.vr memcpy_addr memmove_addr memset_addr memzero",
        r#"module span_client;
        mount core.intrinsics.runtime.mem_raw.{memcpy_addr, memmove_addr, memset_addr};
        fn indirect(f: fn(Int, Int, Int) -> Int, d: Int, s: Int, n: Int) -> Int { f(d, s, n) }
        fn copy(d: Int, s: Int, n: Int) -> Int { memcpy_addr(d, s, n) }
        fn via_move(d: Int, s: Int, n: Int) -> Int { indirect(memmove_addr, d, s, n) }
        fn via_fill(d: Int, b: Int, n: Int) -> Int { indirect(memset_addr, d, b, n) }"#,
    );
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for module in [image, wire] {
        for (name, op) in [
            ("memcpy_addr", Op::CMemcpy),
            ("memmove_addr", Op::CMemmove),
            ("memset_addr", Op::CMemset),
        ] {
            let symbol = format!("core.intrinsics.runtime.mem_raw.{name}");
            let id = module.find_function_by_name(&symbol).unwrap();
            let fd = module.get_function(id).unwrap();
            let start = fd.bytecode_offset as usize;
            let body =
                decode_instructions(&module.bytecode[start..start + fd.bytecode_length as usize])
                    .unwrap();
            assert_eq!(body.iter().filter(|i| matches!(i, Instruction::FfiExtended { sub_op, .. } if *sub_op == op.to_byte())).count(),1,"{name} {body:?}");
            assert!(
                body.iter()
                    .all(|i| !matches!(i, Instruction::Call { .. } | Instruction::CallM { .. })),
                "{body:?}"
            );
        }
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        let mut data = [1u8, 2, 3, 4, 5, 6, 7, 8];
        let p = data.as_mut_ptr() as i64;
        let mut call = |name: &str, dst, src, size| {
            let entry = vm
                .state
                .module
                .find_function_by_name(&format!("span_client.{name}"))
                .unwrap();
            let value = vm
                .execute_function_with_args(entry, &[dst, src, size].map(Value::from_i64))
                .unwrap();
            assert_eq!(value.try_as_i64(), Some(dst));
        };
        for name in ["copy", "via_move", "via_fill"] {
            call(name, 1, 0, -1);
            call(name, 0, 0, 0);
        }
        call("copy", p + 5, p, 3);
        assert_eq!(data, [1, 2, 3, 4, 5, 1, 2, 3]);
        call("via_move", p + 1, p, 6);
        assert_eq!(data, [1, 1, 2, 3, 4, 5, 1, 3]);
        call("via_fill", p + 4, 511, 3);
        assert_eq!(data, [1, 1, 2, 3, 255, 255, 255, 3]);
    }
}
