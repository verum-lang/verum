//! Source declarations and archive relocation share the complete VBC slot space.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    FunctionId,
    codegen::{CodegenConfig, CodegenError, CodegenErrorKind, ItemFailurePolicy, SkipClass, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

const CAPACITY: u32 = u16::MAX as u32 + 1;

fn compiler_with_reserved_slots(count: u32) -> VbcCodegen {
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("slots"));
    for expected in 0..count {
        let name = format!("reserved.{expected}");
        let slot = compiler.ctx_mut().register_thread_local(&name).unwrap();
        assert_eq!(u32::from(slot), expected);
    }
    compiler
}

fn assert_exhausted(error: CodegenError, binding: &str) {
    assert_eq!(error.skip_class(), SkipClass::Fatal);
    assert!(matches!(error.kind, CodegenErrorKind::StaticSlotLimit(ref name) if name.as_str() == binding), "{error}");
}

fn assert_unpublishable(compiler: &mut VbcCodegen, binding: &str) {
    assert_exhausted(compiler.finalize_module_from_state().unwrap_err(), binding);
    assert_exhausted(compiler.finalize_module().unwrap_err(), binding);
}

#[test]
fn last_program_and_thread_slots_work_and_new_source_cannot_alias_them() {
    let mut compiler = compiler_with_reserved_slots(CAPACITY - 2);
    let unit = Parser::new(r#"
        module slots;
        static ROOT: Int = 41;
        @thread_local static mut LAST: Int = 73;
        fn read() -> Int { LAST += 1; ROOT + LAST }
    "#).parse_module().unwrap();
    compiler.collect_unit_declarations(&[&unit]).unwrap();
    compiler.compile_unit_items(&[&unit], ItemFailurePolicy::Strict).unwrap();
    let module = compiler.finalize_module_from_state().unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        let entry = image.find_function_by_name("slots.read").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(115));
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(116));
    }
    for (name, slot) in [("reserved.0", 0), ("slots.ROOT", u16::MAX - 1), ("slots.LAST", u16::MAX)] {
        assert_eq!(compiler.ctx_mut().register_thread_local(name).unwrap(), slot);
    }
    let extra = Parser::new("module slots; static EXTRA: Int = 99;").parse_module().unwrap();
    assert_exhausted(compiler.collect_unit_declarations(&[&extra]).unwrap_err(), "slots.EXTRA");
    assert!(!compiler.ctx_mut().thread_local_vars.contains_key("EXTRA"));
    assert_unpublishable(&mut compiler, "slots.EXTRA");
}

#[test]
fn a_local_static_cannot_reuse_another_declarations_slot() {
    let mut compiler = compiler_with_reserved_slots(CAPACITY);
    let unit = Parser::new("module slots; fn read() -> Int { static KEEP: Int = 7; KEEP }")
        .parse_module().unwrap();
    let failure = compiler.collect_unit_declarations(&[&unit])
        .and_then(|()| compiler.compile_unit_items(&[&unit], ItemFailurePolicy::StubAndContinue).map(|_| ()))
        .unwrap_err();
    assert_exhausted(failure, "slots.read$static$KEEP");
    assert_unpublishable(&mut compiler, "slots.read$static$KEEP");
}

#[test]
fn relocating_an_archive_with_no_slots_cannot_publish_partial_code() {
    let unit = Parser::new("module provider; @thread_local public static IMPORTED: Int = 13;")
        .parse_module().unwrap();
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("provider"));
    let image = producer.compile_module(&unit).unwrap();
    let archive = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    let mut compiler = compiler_with_reserved_slots(CAPACITY);
    compiler.import_archive_module_types(&archive);
    let ids = archive.functions.iter().map(|descriptor| {
        let next = compiler.next_func_id_mut();
        let id = FunctionId(*next);
        *next += 1;
        (descriptor.id.0, id)
    }).collect();
    assert_eq!(compiler.merge_archive_function_bodies(&archive, &ids), 0);
    assert!(!compiler.ctx_mut().thread_local_vars.contains_key("provider.IMPORTED"));
    assert_eq!(compiler.ctx_mut().register_thread_local("reserved.0").unwrap(), 0);
    assert_unpublishable(&mut compiler, "provider.IMPORTED");
}
