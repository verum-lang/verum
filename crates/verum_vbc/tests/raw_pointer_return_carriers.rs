//! A source call preserves raw addresses and exact pointee loads through VBC.
#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{codegen::VbcCodegen, interpreter::Interpreter, value::Value};
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

fn check(ty: &str, pointer: *mut u8, expected: i64) {
    let source = format!(r#"
        fn forward(p: *const {ty}) -> *const {ty} {{ p }}
        fn entry(p: *const {ty}) -> Int {{
            let address = forward(p);
            unsafe {{ *address.offset(1) as Int }}
        }}
    "#);
    let module = VbcCodegen::new().compile_module(&Parser::new(&source).parse_module().unwrap()).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    for module in [module, decoded] {
        let entry = module.find_function_by_name("entry").unwrap();
        let mut vm = Interpreter::new(Arc::new(module));
        let result = vm.execute_function_with_args(entry, &[Value::from_ptr(pointer)]).unwrap();
        assert_eq!(result.try_as_i64(), Some(expected), "{ty}");
    }
}

#[test]
fn returned_addresses_preserve_scalar_width_and_sign() {
    check("Byte", [0u8, 201].as_mut_ptr(), 201);
    check("Int16", [0i16, -130].as_mut_ptr().cast(), -130);
    check("UInt32", [0u32, 4_000_000_000].as_mut_ptr().cast(), 4_000_000_000);
}

#[test]
fn address_casts_observe_live_storage_and_reject_revoked_projections() {
    let source = r#"
        static mut NUMBER: Byte = 23;
        fn shared() -> &unsafe Byte { &NUMBER as &unsafe Byte }
        fn exclusive() -> &mut Byte { &mut NUMBER }
        fn address(data: &unsafe Byte) -> Int { data as Int }
        fn unsigned_address(data: *const Byte) -> USize { data as USize }
    "#;
    let module = VbcCodegen::new().compile_module(&Parser::new(source).parse_module().unwrap()).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    ).unwrap();
    for image in [module, wire] {
        let lookup = |name| image.find_function_by_name(name).unwrap();
        let (shared, exclusive) = (lookup("shared"), lookup("exclusive"));
        let (address, unsigned) = (lookup("address"), lookup("unsigned_address"));
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let mut bytes = [23u8, 23];
        for byte in &mut bytes {
            let pointer = std::ptr::from_mut(byte);
            for entry in [address, unsigned] {
                let result = vm.execute_function_with_args(entry, &[Value::from_ptr(pointer)]).unwrap();
                assert_eq!(result.try_as_i64(), Some(pointer as usize as i64));
            }
        }
        let grant = vm.execute_function(shared).unwrap();
        let observed = vm.execute_function_with_args(address, &[grant]).unwrap().try_as_i64().unwrap();
        assert_ne!(observed, 0);
        vm.execute_function(exclusive).unwrap();
        assert!(matches!(vm.execute_function_with_args(address, &[grant]),
            Err(verum_vbc::interpreter::InterpreterError::CbgrViolation { .. })));
    }
}

#[test]
fn generic_raw_memory_operations_use_the_declared_scalar_width() {
    let source = r#"
        module scalar_access;
        mount core.intrinsics.memory.{ptr_read, ptr_write};
        fn exchange<T>(address: *mut T, value: T) -> T {
            unsafe {
                let before = ptr_read<T>(address);
                ptr_write<T>(address, value);
                before
            }
        }
        fn byte(address: *mut Byte) -> Byte { exchange<Byte>(address, 37_u8) }
        fn signed(address: *mut Int16) -> Int16 { exchange<Int16>(address, -311_i16) }
        fn large(address: *mut UInt32) -> UInt32 { exchange<UInt32>(address, 3900000000_u32) }
        fn single(address: *mut Float32, replacement: Float32) -> Float32 {
            exchange<Float32>(address, replacement)
        }
    "#;
    let memory = selected_stdlib::source_unit("intrinsics/memory.vr", "ptr_read ptr_write", 1);
    let client = Parser::new(source).parse_module().unwrap();
    let units = [&memory, &client];
    let mut generator = VbcCodegen::new();
    generator.initialize();
    generator.collect_unit_declarations(&units).unwrap();
    generator.resolve_pending_imports();
    generator.compile_unit_items(&units, verum_vbc::codegen::ItemFailurePolicy::Strict).unwrap();
    let module = generator.finalize_module().unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [module, verum_vbc::deserialize::deserialize_module(&bytes).unwrap()] {
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let run = |vm: &mut Interpreter, name, args: &[Value]| {
            let id = vm.state.module.find_function_by_name(name).unwrap();
            vm.execute_function_with_args(id, args).unwrap()
        };
        // Every address has eight readable/writable bytes. Neighbors diagnose
        // an incorrectly wide access without reading beyond the allocation.
        let mut bytes = [19_u8, 201, 57, 58, 59, 60, 61, 62, 63];
        let ptr = Value::from_ptr((&mut bytes[1]) as *mut u8);
        assert_eq!(run(&mut vm, "scalar_access.byte", &[ptr]).try_as_i64(), Some(201));
        assert_eq!(bytes, [19, 37, 57, 58, 59, 60, 61, 62, 63]);
        let mut halves = [112_i16, -130, 151, -223, 311];
        let ptr = Value::from_ptr(std::ptr::from_mut(&mut halves[1]).cast::<u8>());
        assert_eq!(run(&mut vm, "scalar_access.signed", &[ptr]).try_as_i64(), Some(-130));
        assert_eq!(halves, [112, -311, 151, -223, 311]);
        let mut words = [17_u32, 4_000_000_000, 0x1122_3344];
        let ptr = Value::from_ptr(std::ptr::from_mut(&mut words[1]).cast::<u8>());
        assert_eq!(run(&mut vm, "scalar_access.large", &[ptr]).try_as_i64(), Some(4_000_000_000));
        assert_eq!(words, [17, 3_900_000_000, 0x1122_3344]);
        let mut floats = [2.5_f32, -7.25, 31.5];
        let ptr = Value::from_ptr(std::ptr::from_mut(&mut floats[1]).cast::<u8>());
        assert_eq!(run(&mut vm, "scalar_access.single", &[ptr, Value::from_f64(9.75)]).as_f64(), -7.25);
        assert_eq!(floats, [2.5, 9.75, 31.5]);
    }
}

#[test]
fn packed_array_exchange_uses_the_declared_sign_and_preserves_neighbors() {
    let source = r#"
        module packed_exchange;
        mount core.base.memory.replace;

        fn signed(index: Int) -> Int8 {
            let mut xs: [Int8; 10] = [11_i8; 10];
            xs[1] = -12;
            let old = replace<Int8>(&mut xs[index], -37);
            assert(xs[0] == 11 && xs[1] == -37 && xs[2] == 11);
            old
        }
        fn unsigned() -> Byte {
            let mut xs: [Byte; 10] = [11_u8; 10];
            xs[1] = 244;
            let old = replace<Byte>(&mut xs[1], 219);
            assert(xs[0] == 11 && xs[1] == 219 && xs[2] == 11);
            old
        }
        fn half(index: Int) -> Int16 {
            let mut xs: [Int16; 6] = [13_i16; 6];
            xs[1] = -311;
            let old = replace<Int16>(&mut xs[index], -513);
            assert(xs[0] == 13 && xs[1] == -513 && xs[2] == 13);
            old
        }
    "#;
    let memory = selected_stdlib::source_unit("base/memory.vr", "replace", 1);
    let client = Parser::new(source).parse_module().unwrap();
    let units = [&memory, &client];
    let mut generator = VbcCodegen::new();
    generator.initialize();
    generator.collect_unit_declarations(&units).unwrap();
    generator.resolve_pending_imports();
    generator.compile_unit_items(&units, verum_vbc::codegen::ItemFailurePolicy::Strict).unwrap();
    let module = generator.finalize_module().unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [module, verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()] {
        let signed = image.find_function_by_name("packed_exchange.signed").unwrap();
        let unsigned = image.find_function_by_name("packed_exchange.unsigned").unwrap();
        let half = image.find_function_by_name("packed_exchange.half").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let index = &[Value::from_i64(1)];
        assert_eq!(vm.execute_function_with_args(signed, index).unwrap().try_as_i64(), Some(-12));
        assert_eq!(vm.execute_function(unsigned).unwrap().try_as_i64(), Some(244));
        assert_eq!(vm.execute_function_with_args(half, index).unwrap().try_as_i64(), Some(-311));
        for (entry, invalid) in [(signed, -1), (signed, 10), (half, -1), (half, 6)] {
            let error = vm.execute_function_with_args(entry, &[Value::from_i64(invalid)]).unwrap_err();
            assert!(matches!(error, verum_vbc::interpreter::InterpreterError::IndexOutOfBounds { .. }), "{error:?}");
        }
    }
}

#[test]
fn casting_a_pointer_field_loads_its_address_and_borrowing_it_addresses_the_slot() {
    let source = r#"
        type Buffer is { pad: Int, data: *mut Byte };
        fn first(buffer: &Buffer) -> *const Byte { buffer.data as *const Byte }
        fn entry(pointer: *mut Byte) -> Int {
            let buffer = Buffer { pad: 19, data: pointer };
            let address = first(&buffer);
            let slot = (&buffer.data) as *const *mut Byte;
            if address as Int != pointer as Int || slot as Int == address as Int { return 1; }
            unsafe { *address.offset(1) as Int }
        }
    "#;
    let module = VbcCodegen::new().compile_module(&Parser::new(source).parse_module().unwrap()).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let mut data = [17_u8, 201, 33];
    for image in [module, verum_vbc::deserialize::deserialize_module(&bytes).unwrap()] {
        let entry = image.find_function_by_name("entry").unwrap();
        let mut vm = Interpreter::new(Arc::new(image));
        assert_eq!(vm.execute_function_with_args(entry, &[Value::from_ptr(data.as_mut_ptr())])
            .unwrap().try_as_i64(), Some(201));
    }
}
