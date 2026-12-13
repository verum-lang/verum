//! T0870 — reaching a name through its full path must not cost more
//! than reaching it through a `mount`.
//!
//! Both spellings name the same function and produce the same program:
//!
//! ```verum
//! mount core.time.Duration;   fn main() { Duration.from_secs(30); }
//! fn main() { core.time.Duration.from_secs(30); }
//! ```
//!
//! Measured before the fix, on that one-line program: the mounted
//! spelling loaded **11** archive modules (9,886 functions) and ran in
//! under a second; the qualified spelling loaded **582** modules
//! (48,815 functions) and took **6 minutes 19 seconds**. The docs teach
//! the qualified form as the way to use a name once without importing
//! it, so a documented idiom read as a hang.
//!
//! The cost is asserted as a MODULE COUNT rather than a wall-clock
//! time. A timing assertion on a shared machine measures the
//! neighbours; the module count is the thing that actually differs, and
//! it is stable.

use verum_fast_parser::Parser;

/// Load the embedded archive against a source module and report how many
/// archive modules the lazy loader pulled in.
fn modules_loaded(code: &str) -> usize {
    let mut parser = Parser::new(code);
    let module = parser.parse_module().expect("parse should succeed");

    let mut codegen = verum_vbc::codegen::VbcCodegen::new();
    codegen.register_builtin_variants();

    let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive()
        .expect("the embedded runtime archive must be available for this gate");

    let cache = verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(&archive);
    let (fn_modules, _type_modules) = cache.apply_lazy_with_types(&mut codegen,
        &module,
        // No sibling modules: this gate measures the cost of loading ONE
        // module's qualified paths, and an empty slice is what the call
        // did before 658e30c9c gave the method a fourth parameter.
        &[],
    ).expect("valid archive");
    fn_modules
}

const MOUNTED: &str = r#"
mount core.time.Duration;

fn main() {
    let d = Duration.from_secs(30);
    print("x");
}
"#;

const QUALIFIED: &str = r#"
fn main() {
    let d = core.time.Duration.from_secs(30);
    print("x");
}
"#;

/// The control. If the mounted spelling ever stops being frugal, the
/// ratio below would pass for the wrong reason.
#[test]
fn the_mounted_spelling_loads_a_handful_of_modules() {
    let mounted = modules_loaded(MOUNTED);
    assert!(
        mounted > 0,
        "the mounted spelling must load SOMETHING — a zero here means \
         the harness never reached the archive"
    );
    assert!(
        mounted <= 60,
        "the mounted spelling loaded {mounted} modules; it used to load 11, \
         and this gate compares against it"
    );
}

#[test]
fn a_qualified_path_costs_the_same_order_as_a_mount() {
    let mounted = modules_loaded(MOUNTED);
    let qualified = modules_loaded(QUALIFIED);

    // Deliberately generous: the point is to catch a cliff, not to pin
    // an exact number that legitimate stdlib growth would break.
    assert!(
        qualified <= mounted * 3,
        "reaching a name through its full path loaded {qualified} archive \
         modules where the mounted spelling loaded {mounted}. Both name the \
         same function. The gap was 582 vs 11 when this was first measured, \
         and it read as a hang."
    );
}

/// The dependency copy in a retained body can identify a protocol
/// implementation, but only the declaring archive owns the function.
#[test]
fn print_retains_checked_iterator_slots_without_publishing_a_sibling() {
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    use verum_vbc::{FunctionId, TypeRef, types::TypeId};
    let archive =
        verum_compiler::embedded_stdlib_vbc::get_runtime_archive().expect("fresh embedded runtime");
    let source = Parser::new("fn main() { print(\"smoke\"); }\n")
        .parse_module()
        .unwrap();
    let mut config = CodegenConfig::new("main");
    config.strict_codegen = true;
    let mut codegen = VbcCodegen::with_config(config);
    codegen.initialize();
    codegen.register_builtin_variants();
    codegen.register_stdlib_constants();
    codegen.register_stdlib_intrinsics();
    codegen.register_runtime_io_functions();
    let cache = verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(archive);
    let (loaded, _) = cache
        .apply_lazy_with_types(&mut codegen, &source, &[])
        .unwrap();
    assert!(
        loaded > 0 && loaded <= 60 && loaded < archive.module_count(),
        "unexpected closure of {loaded} groups"
    );
    codegen.collect_protocol_definitions(&source);
    codegen.collect_unit_declarations(&[&source]).unwrap();
    codegen.mark_user_defined_types(&source);
    codegen.resolve_pending_imports();
    codegen.compile_pending_default_methods().unwrap();
    codegen.compile_module_items(&source).unwrap();
    let mut module = codegen.finalize_module().expect("strict assembly");
    module.synthesize_intrinsic_band_wrappers();
    module.resolve_protocol_dispatch();
    let next = module
        .strings
        .lookup("dyn:core.base.iterator.Iterator.next")
        .unwrap();
    let receiver = |arg| TypeRef::instantiated(TypeId::RANGE, [TypeRef::Concrete(arg)]);
    let method = |arg| {
        let expected = receiver(arg);
        let (id, args) = module
            .try_bound_method(&expected, next, 0)
            .unwrap()
            .unwrap();
        let body = module.get_function(id).unwrap();
        assert_eq!(body.source_receiver.as_ref(), Some(&expected));
        assert!(args.is_empty() && body.has_source_body && body.has_definition());
        id
    };
    let signed = method(TypeId::INT);
    let unsigned = method(TypeId::U64);
    assert_ne!(signed, unsigned);
    assert!(
        module
            .try_bound_method(&receiver(TypeId::BOOL), next, 0)
            .is_err()
    );
    use verum_vbc::{
        Instruction,
        mono::{InstantiationGraph, discover_call_instantiations},
    };
    let mut calls = verum_common::List::new();
    for function in &module.functions {
        if !module
            .get_string(function.name)
            .is_some_and(|name| name.starts_with("core.io."))
        {
            continue;
        }
        let start = function.bytecode_offset as usize;
        let bytes = &module.bytecode[start..start + function.bytecode_length as usize];
        let body = verum_vbc::bytecode::decode_instructions(bytes).unwrap();
        for pair in body.windows(2) {
            if let [
                Instruction::BindMethodReceiver { type_ref },
                Instruction::CallM { method_id, .. },
            ] = pair
                && *method_id == next.0
                && *type_ref == receiver(TypeId::INT)
            {
                discover_call_instantiations(
                    &module,
                    pair,
                    function.func_id_base,
                    &mut InstantiationGraph::new(),
                )
                .expect("an actual retained call needs its dependency's body");
                calls.push(([pair[0].clone(), pair[1].clone()], function.func_id_base));
            }
        }
    }
    assert!(
        !calls.is_empty(),
        "expected an actual Range<Int> call from an imported body"
    );

    // A real retained call must need that exact slot. Substituting another
    // implementation of the same protocol member cannot satisfy it.
    let mut replaced = 0;
    for owner in module.types.iter_mut().filter(|ty| ty.id == TypeId::RANGE) {
        for row in &mut owner.protocols {
            for id in &mut row.methods {
                if FunctionId(*id) == signed {
                    *id = unsigned.0;
                    replaced += 1;
                }
            }
        }
    }
    assert!(replaced > 0);
    assert!(
        module
            .try_bound_method(&receiver(TypeId::INT), next, 0)
            .is_err()
    );
    for (pair, base) in calls {
        let failure =
            discover_call_instantiations(&module, &pair, base, &mut InstantiationGraph::new())
                .expect_err("wrong concrete receiver");
        assert!(failure.to_string().contains("Iterator.next"), "{failure}");
    }
}
