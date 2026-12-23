//! Replacing runtime bodies must release old LLVM uses, retaining call edges.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, platform_ir::PlatformIR};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::{BasicValue, BasicValueEnum}};
use verum_vbc::codegen::VbcCodegen;

#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[cfg(target_os = "macos")]
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

#[cfg(target_os = "macos")]
#[test]
fn owning_iterator_executes_the_standard_library_constructor() {
    let module = stdlib_client::module(
        "mod.vr \n\
         base/mod.vr Hasher\n\
         base/maybe.vr Maybe\n\
         base/iterator.vr Iterator Iterator#next Iterator#size_hint \
             IntoIterator IntoIterator#into_iter ExactSizeIterator ExactSizeIterator#len\n\
         base/protocols.vr Hash Hash#hash Hash#hash_value Eq PartialEq PartialEq#eq \
             Hasher Hasher#write_int Hasher#write Hasher#write_byte Hasher#finish \
             DefaultHasher DefaultHasher.new Hasher@DefaultHasher.write \
             Hasher@DefaultHasher.write_byte Hasher@DefaultHasher.write_int Hasher@DefaultHasher.finish\n\
         base/primitives.vr Eq@Int PartialEq@Int.eq Hash@Int.hash_value Hash@Int.hash Int.rotate_left\n\
         intrinsics/bitwise.vr rotl\n\
         intrinsics/arithmetic.vr eq\n\
         intrinsics/memory.vr null_ptr_mut\n\
         collections/map.vr Map Slot MapIntoIter Map<K,V>.new IntoIterator@Map<K,V>.into_iter \
         MapIntoIter<K,V>.from_map ExactSizeIterator@MapIntoIter<K,V>.len",
        r#"
        module owning_client;
        mount core.collections.map.{Map, MapIntoIter};
        mount core.base.iterator.{IntoIterator, ExactSizeIterator};
        fn main() -> Int {
            let items = Map<Int, Int>.new();
            let cursor: MapIntoIter<Int, Int> = items.into_iter();
            if cursor.len() == 0 { 73 } else { 1 }
        }
        "#,
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |image| {
        assert!(image.get_functions().any(|f| {
            let name = f.get_name().to_string_lossy();
            name.contains("MapIntoIter") && name.contains("from_map") && f.count_basic_blocks() > 0
        }));
    });
}

#[cfg(target_os = "macos")]
#[test]
fn user_iterator_method_executes_in_the_linked_image() {
    source_image::run(
        r#"
        type MapIntoIter is { value: Int };
        implement MapIntoIter {
            fn next(&self) -> Int { self.value + 1 }
        }
        fn main() -> Int {
            let it = MapIntoIter { value: 72 };
            it.next()
        }
        "#,
    );
}

#[test]
fn full_module_has_no_detached_runtime_users() {
    let vbc = VbcCodegen::new().compile_module(
        &Parser::new("fn main() {}").parse_module().unwrap()).unwrap();
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(&context,
        LoweringConfig::debug("runtime-replacement").with_debug_info(false));
    lower.lower_module(&vbc).unwrap();
    lower.module().verify().unwrap();
}

#[test]
fn repeated_platform_emission_preserves_tls_calls_without_orphan_users() {
    let context = Context::create();
    let vbc = VbcCodegen::new().compile_module(
        &Parser::new("fn main() {}").parse_module().unwrap()).unwrap();
    let mut lower = VbcToLlvmLowering::new(&context,
        LoweringConfig::debug("tls-replacement").with_debug_info(false));
    lower.lower_module(&vbc).unwrap();
    let module = lower.module();
    let platform = PlatformIR::new(&context);
    let get = module.get_function("verum_tls_get").unwrap();
    let builder = context.create_builder();
    let caller = module.add_function("tls_existing_caller", context.i64_type().fn_type(&[], false), None);
    builder.position_at_end(context.append_basic_block(caller, "entry"));
    let call = builder.build_call(get, &[context.i64_type().const_zero().into()], "tls").unwrap();
    let result: BasicValueEnum = call.try_as_basic_value().basic().unwrap();
    builder.build_return(Some(&result)).unwrap();
    for _ in 0..2 {
        platform.emit_platform_functions(module).unwrap();
        assert_eq!(get, module.get_function("verum_tls_get").unwrap());
        assert_eq!(call.get_called_fn_value(), Some(get));
        assert!(module.get_global("__verum_tls_slots").unwrap().as_pointer_value().get_first_use().is_none());
        module.verify().unwrap();
    }
}

#[test]
fn incomplete_installed_context_runtime_is_reported() {
    let vbc = VbcCodegen::new().compile_module(
        &Parser::new("fn main() {}").parse_module().unwrap()).unwrap();
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(&context,
        LoweringConfig::debug("partial-context").with_debug_info(false));
    lower.lower_module(&vbc).unwrap();
    let module = lower.module();
    let previous = module.get_function("verum_ctx_get").unwrap();
    previous.as_global_value().set_name("old_context_entry");
    module.add_function("verum_ctx_get", previous.get_type(), None);
    let error = PlatformIR::new(&context).emit_platform_functions(module).unwrap_err();
    assert!(error.to_string().contains("incomplete installed context runtime"), "{error}");
}

#[test]
fn iterator_names_never_authorize_replacing_a_valid_body_with_a_trap() {
    use verum_llvm::values::AnyValue;
    let vbc = VbcCodegen::new()
        .compile_module(&Parser::new("fn main() {}").parse_module().unwrap())
        .unwrap();
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("iterator-bodies").with_debug_info(false),
    );
    let names = [
        "core.collections.map.MapIntoIter.from_map$mono$abc",
        "user.MapDrain.next",
        "user.OccupiedEntry.get",
        "user.VacantEntry.insert",
        "user.SetDrain.next",
        "user.SetIntoIter.next",
    ];
    let int = context.i64_type();
    let builder = context.create_builder();
    for name in names {
        let function = lower.module().add_function(name, int.fn_type(&[], false), None);
        builder.position_at_end(context.append_basic_block(function, "entry"));
        builder.build_return(Some(&int.const_int(91, false))).unwrap();
    }

    lower.lower_module(&vbc).unwrap();
    lower.verify().unwrap();
    for name in names {
        let body = lower.module().get_function(name).unwrap().print_to_string().to_string();
        assert!(body.contains("ret i64 91"), "{name}: {body}");
        assert!(!body.contains("verum_panic"), "{name}: {body}");
    }
}
