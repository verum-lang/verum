//! Managed static references use the declaring slot across calls and archive relocation.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, Reg, VbcModule,
    bytecode::{decode_instruction, encode_instruction},
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn compile(source: &str) -> VbcModule {
    let ast = Parser::new(source).parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new("storage")).compile_module(&ast).unwrap()
}

fn run(module: VbcModule, name: &str) -> i64 {
    let entry = module.find_function_by_name(name).unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    vm.run_global_ctors().unwrap();
    vm.execute_function(entry).unwrap().try_as_i64().unwrap()
}

#[test]
fn aliased_program_and_thread_scalars_share_their_declared_native_storage() {
    let original = compile(r#"
        type Counter is UInt64;
        type Ticket is Counter;
        type Small is Int16;
        static mut NUMBER: Ticket = 17;
        @thread_local static mut DELTA: Small = -7;
        unsafe fn raw_read<T>(address: *const T) -> T { @intrinsic("ptr_read", address) }
        unsafe fn raw_write<T>(address: *mut T, value: T) { @intrinsic("ptr_write", address, value) }
        fn probe() -> Int {
            unsafe {
                let ticket = &mut NUMBER as *mut UInt64;
                let delta = &mut DELTA as *mut Int16;
                if raw_read(ticket as *const UInt64) != 17 || raw_read(delta as *const Int16) != -7 { return 11; }
                raw_write(ticket, 73 as UInt64);
                raw_write(delta, -31 as Int16);
                if (NUMBER as UInt64) != 73 || (DELTA as Int16) != -31 { return 12; }
                NUMBER = 97;
                if raw_read(ticket as *const UInt64) != 97 { return 13; }
            }
            73
        }"#);
    let wire = deserialize_module_validated(&serialize_module(&original).unwrap()).unwrap();
    for module in [original, wire] {
        let slots = module.source_static_declarations().unwrap();
        assert!(slots.iter().any(|d| !d.thread_local && d.scalar == Some(verum_vbc::TypeId::U64)));
        assert!(slots.iter().any(|d| d.thread_local && d.scalar == Some(verum_vbc::TypeId::I16)));
        assert_eq!(run(module, "storage.probe"), 73);
    }
}

#[cfg(all(target_os = "macos", feature = "ffi"))]
#[test]
fn darwin_uses_the_integer_key_written_into_its_declared_static() {
    let original = compile(include_str!("fixtures/darwin_pthread_key.vr"));
    let wire = deserialize_module_validated(&serialize_module(&original).unwrap()).unwrap();
    for module in [original, wire] {
        assert_eq!(module.source_static_declarations().unwrap()[0].scalar, Some(verum_vbc::TypeId::U64));
        let getter = module.find_ffi_symbol("pthread_getspecific").unwrap();
        assert_eq!(module.get_ffi_symbol(getter).unwrap().signature.param_types.as_slice(),
            &[verum_vbc::module::CType::Size]);
        assert_eq!(run(module, "darwin_key.main"), 73);
    }
}

#[test]
fn returned_references_borrow_the_static_across_frame_reuse() {
    let module = compile(r#"
        type Token is { id: Int };
        type Stored<T> is { value: &T };
        static ROOT: Token = Token { id: 73 };
        static mut NUMBER: Int = 17;
        fn store<T>(value: &T) -> Stored<T> { Stored { value: value } }
        fn saved() -> Stored<Token> { store(&ROOT) }
        fn number() -> &mut Int { &mut NUMBER }
        fn shadow(ROOT: Int) -> Int { let local = &ROOT; *local }
        fn probe() -> Int {
            let token = saved();
            let mut cell = number();
            *cell = 29;
            if shadow(41) != 41 || NUMBER != 29 { return 0; }
            token.value.id
        }
    "#);
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        assert_eq!(run(image, "storage.probe"), 73);
    }
}

#[test]
fn borrowed_methods_use_the_declared_program_or_thread_slot() {
    let module = compile(r#"
        type Counter is { value: Int };
        implement Counter {
            fn install(&mut self, value: Int) -> Int {
                let old = self.value;
                *self = Counter { value: value };
                old
            }
            fn borrowed(&self) -> &Counter { self }
        }
        static mut ROOT: Counter = Counter { value: 7 };
        @thread_local static mut THREAD: Counter = Counter { value: 11 };
        fn saved() -> &Counter { ROOT.borrowed() }
        fn shadow(mut ROOT: Counter) -> Int { ROOT.install(19); ROOT.value }
        fn explicit(cell: &mut Counter) -> Int { cell.install(43) }
        fn probe() -> Int {
            if ROOT.install(41) != 7 || THREAD.install(73) != 11 { return -1; }
            let held = saved();
            if shadow(Counter { value: 5 }) != 19 { return -2; }
            if held.value != 41 || THREAD.value != 73 { return -3; }
            if explicit(&mut ROOT) != 41 { return -4; }
            ROOT.value + THREAD.value
        }
    "#);
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        assert_eq!(run(image, "storage.probe"), 116);
    }
}

#[test]
fn archive_relocates_reads_and_borrows_to_the_same_slot() {
    let ast = Parser::new(r#"
        module provider;
        public static NUMBER: Int = 73;
        public type Counter is { value: Int };
        implement Counter {
            public fn install(&mut self, value: Int) -> Int {
                let old = self.value;
                *self = Counter { value: value };
                old
            }
        }
        public static mut COUNT: Counter = Counter { value: 17 };
        public fn swap() -> Int { COUNT.install(71) }
        public fn borrowed() -> &Int { &NUMBER }
        public fn value() -> Int { NUMBER }
    "#).parse_module().unwrap();
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("provider"));
    let product = producer.compile_module(&ast).unwrap();
    let library = deserialize_module_validated(&serialize_module(&product).unwrap()).unwrap();
    let mut consumer = VbcCodegen::with_config(CodegenConfig::new("app"));
    assert_eq!(consumer.ctx_mut().register_thread_local("other").unwrap(), 0);
    consumer.import_archive_module_types(&library);
    let ids = library.functions.iter().map(|f| {
        let next = consumer.next_func_id_mut();
        let imported = verum_vbc::FunctionId(*next);
        *next += 1;
        (f.id.0, imported)
    }).collect();
    assert!(consumer.merge_archive_function_bodies(&library, &ids) > 0);
    let app = Parser::new(r#"
        module app;
        fn probe(r: &Int) -> Int {
            let qualified = &provider.NUMBER;
            if *qualified == 73 { *r } else { 0 }
        }
    "#).parse_module().unwrap();
    consumer.collect_unit_declarations(&[&app]).unwrap();
    consumer.compile_unit_items(&[&app], ItemFailurePolicy::Strict).unwrap();
    let image = consumer.finalize_module_from_state().unwrap();
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for module in [image, wire] {
        let borrowed = module.find_function_by_name("provider.borrowed").unwrap();
        let value = module.find_function_by_name("provider.value").unwrap();
        let probe = module.find_function_by_name("app.probe").unwrap();
        let swap = module.find_function_by_name("provider.swap").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let reference = vm.execute_function(borrowed).unwrap();
        assert_eq!(vm.execute_function(value).unwrap().try_as_i64(), Some(73));
        assert_eq!(vm.execute_function_with_args(probe, &[reference]).unwrap().try_as_i64(), Some(73));
        assert_eq!(vm.execute_function(swap).unwrap().try_as_i64(), Some(17));
        assert_eq!(vm.execute_function(swap).unwrap().try_as_i64(), Some(71));
    }
}

#[test]
fn persistent_borrows_validate_their_wire_revision_and_permissions() {
    let mut bytes = Default::default();
    let instruction = Instruction::StaticSlotRef {
        dst: Reg(307), slot: 531, mutable: true, thread_local: false,
        type_ref: verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::INT),
    };
    encode_instruction(&instruction, &mut bytes);
    assert_eq!(decode_instruction(&bytes, &mut 0).unwrap(), instruction);
    *bytes.last_mut().unwrap() = 4;
    assert!(decode_instruction(&bytes, &mut 0).is_err());

    let previous = verum_vbc::format::STATIC_SLOT_REFERENCE_VERSION - 1;
    for (source, uses_borrow) in [
        ("static N: Int = 13; fn read() -> &Int { &N }", true),
        ("@thread_local static N: Int = 13; fn read() -> Int { N }", false),
    ] {
        let mut bytes = serialize_module(&compile(source)).unwrap();
        bytes[6..8].copy_from_slice(&previous.to_le_bytes());
        let image = deserialize_module_validated(&bytes);
        if uses_borrow {
            assert!(image.is_err(), "an old archive cannot contain persistent storage instructions");
        } else {
            assert_eq!(run(image.unwrap(), "storage.read"), 13);
        }
    }
}

#[test]
fn each_reference_tier_addresses_the_initialized_scalar() {
    for qualifier in ["", "checked ", "unsafe "] {
        let module = compile(&format!(r#"
            static NUMBER: Int = 89;
            fn saved() -> &{qualifier}Int {{ &{qualifier}NUMBER }}
            fn unused(n: Int) -> Int {{ n + 4 }}
            fn probe() -> Int {{
                let reference = saved();
                if unused(5) == 9 {{ *reference }} else {{ 0 }}
            }}
        "#));
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            assert_eq!(run(image, "storage.probe"), 89);
        }
    }
}

#[test]
fn conflicting_grants_and_reset_retire_only_the_issued_reference() {
    let module = compile(r#"
        static mut NUMBER: Int = 19;
        static OTHER: Int = 23;
        fn shared() -> &Int { &NUMBER }
        fn exclusive() -> &mut Int { &mut NUMBER }
        fn other() -> &Int { &OTHER }
        fn read(value: &Int) -> Int { *value }
    "#);
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        let get = |name| image.find_function_by_name(&format!("storage.{name}")).unwrap();
        let (shared, exclusive, other, read) = (get("shared"), get("exclusive"), get("other"), get("read"));
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let grant = vm.execute_function(shared).unwrap();
        let sibling = vm.execute_function(other).unwrap();
        let writer = vm.execute_function(exclusive).unwrap();
        assert_eq!(vm.execute_function_with_args(read, &[sibling]).unwrap().try_as_i64(), Some(23));
        assert_eq!(vm.execute_function_with_args(read, &[writer]).unwrap().try_as_i64(), Some(19));
        assert!(vm.execute_function_with_args(read, &[grant]).is_err());
        vm.reset();
        vm.run_global_ctors().unwrap();
        let fresh = vm.execute_function(other).unwrap();
        assert_eq!(vm.execute_function_with_args(read, &[fresh]).unwrap().try_as_i64(), Some(23));
        assert!(vm.execute_function_with_args(read, &[sibling]).is_err());
    }
}

#[test]
fn managed_reads_preserve_nonzero_fixed_array_initializers() {
    let module = compile("static NUMBERS: [Int; 3] = [19, 23, 41]; fn probe() -> Int { NUMBERS[1] }");
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        assert_eq!(run(image, "storage.probe"), 23);
    }
}

#[test]
fn two_program_instances_own_independent_initialized_cells() {
    let module = compile("static mut NUMBER: Int = 17; fn change() { NUMBER = 73; } fn read() -> Int { NUMBER }");
    let bytes = serialize_module(&module).unwrap();
    for image in [module, deserialize_module_validated(&bytes).unwrap()] {
        let change = image.find_function_by_name("storage.change").unwrap();
        let read = image.find_function_by_name("storage.read").unwrap();
        let mut first = Interpreter::try_new_validated(image.clone().into()).unwrap();
        let mut second = Interpreter::try_new_validated(image.into()).unwrap();
        first.run_global_ctors().unwrap();
        second.run_global_ctors().unwrap();
        first.execute_function(change).unwrap();
        assert_eq!(first.execute_function(read).unwrap().try_as_i64(), Some(73));
        assert_eq!(second.execute_function(read).unwrap().try_as_i64(), Some(17));
    }
}

#[test]
fn equal_local_static_names_in_different_modules_use_distinct_cells() {
    let first = Parser::new("module alpha; public fn read() -> Int { static ROOT: Int = 19; *(&ROOT) }").parse_module().unwrap();
    let second = Parser::new("module beta; public fn read() -> Int { static ROOT: Int = 73; *(&ROOT) }").parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("storage"));
    compiler.collect_unit_declarations(&[&first, &second]).unwrap();
    compiler.compile_unit_items(&[&first, &second], ItemFailurePolicy::Strict).unwrap();
    let original = compiler.finalize_module_from_state().unwrap();
    let wire = deserialize_module_validated(&serialize_module(&original).unwrap()).unwrap();
    for image in [original, wire] {
        assert_eq!(run(image.clone(), "alpha.read"), 19);
        assert_eq!(run(image, "beta.read"), 73);
    }
}

#[test]
fn restarting_initialization_retries_only_the_failed_initializer() {
    let original = compile(r#"
        static mut ATTEMPTS: Int = 0;
        fn attempt() -> Int {
            ATTEMPTS += 1;
            if ATTEMPTS == 1 { panic("first attempt"); }
            73
        }
        static VALUE: Int = attempt();
        fn attempts() -> Int { ATTEMPTS }
        fn value() -> Int { VALUE }
    "#);
    let wire = deserialize_module_validated(&serialize_module(&original).unwrap()).unwrap();
    for image in [original, wire] {
        let attempts = image.find_function_by_name("storage.attempts").unwrap();
        let value = image.find_function_by_name("storage.value").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert!(vm.run_global_ctors().is_err());
        assert_eq!(vm.execute_function(attempts).unwrap().try_as_i64(), Some(1));
        vm.run_global_ctors().unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(attempts).unwrap().try_as_i64(), Some(2));
        assert_eq!(vm.execute_function(value).unwrap().try_as_i64(), Some(73));
        vm.reset();
        assert!(vm.run_global_ctors().is_err());
        assert_eq!(vm.execute_function(attempts).unwrap().try_as_i64(), Some(1));
    }
}

#[test]
fn scalar_statics_share_their_bytes_across_managed_raw_and_volatile_access() {
    let source = include_str!("fixtures/static_scalar_access.vr");
    let module = compile(source);
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] { assert_eq!(run(image, "storage.probe"), 0); }
}

#[test]
fn atomic_operations_access_the_declared_integer_width_of_a_static() {
    for width in [8, 16, 32, 64] {
        let module = compile(&format!(r#"
            static mut CELL: UInt{width} = 31;
            fn probe() -> Int {{
                let previous = @intrinsic("atomic_fetch_add_u{width}", &mut CELL, 42_u{width}, 0_u8);
                let current = @intrinsic("atomic_load_u{width}", &CELL, 0_u8);
                previous as Int * 100 + current as Int
            }}
        "#));
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            assert_eq!(run(image, "storage.probe"), 3173, "UInt{width}");
        }
    }
}

#[test]
fn an_atomic_load_refuses_a_mismatched_static_storage_layout() {
    for (ty, initial) in [("UInt16", "73"), ("Float32", "1.0"), ("Bool", "true")] {
        let module = compile(&format!(r#"
            static CELL: {ty} = {initial};
            fn probe() -> Int {{ @intrinsic("atomic_load_u32", &CELL, 0_u8) as Int }}
        "#));
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            let entry = image.find_function_by_name("storage.probe").unwrap();
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let error = vm.execute_function(entry).expect_err("wrong physical cell");
            assert!(error.to_string().contains("integer width or type"), "{ty} {error}");
        }
    }
}

#[test]
fn scalar_statics_keep_the_declared_width_sign_and_float_encoding() {
    let module = compile(include_str!("fixtures/static_scalar_encoding.vr"));
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] { assert_eq!(run(image, "storage.probe"), 0); }
}

#[test]
fn legacy_scalar_mirrors_require_the_publication_on_every_entry_path() {
    use verum_vbc::instruction::MemSubOpcode;
    use verum_vbc::module::scalar_initializer_mirror;
    use verum_vbc::{Instruction, Reg};
    let value = Reg(0);
    let address = Reg(1);
    let mut raw = vec![address.0 as u8];
    raw.extend(67u16.to_le_bytes());
    let mut body = vec![
        Instruction::Jmp { offset: 1 },
        Instruction::ProgramStaticSet { slot: 67, value },
        Instruction::MemExtended { sub_op: MemSubOpcode::StaticMutAddr.to_byte(), operands: raw },
        Instruction::MemExtended { sub_op: MemSubOpcode::PtrWrite.to_byte(), operands: vec![address.0 as u8, value.0 as u8, 8] },
        Instruction::Ret { value },
    ];
    assert_eq!(scalar_initializer_mirror(&body, 67), Some(3));
    body[0] = Instruction::Jmp { offset: 2 };
    assert_eq!(scalar_initializer_mirror(&body, 67), None);
    body[0] = Instruction::Jmp { offset: 3 };
    assert_eq!(scalar_initializer_mirror(&body, 67), None);
}
