//! T1744: one archive-local function keeps one consumer ID per compilation.
use super::{ArchiveCtxCache, SymbolGraph};
use verum_common::{List, Shared};
use verum_fast_parser::Parser;
use verum_vbc::archive::{ArchiveBuilder, VbcArchive, read_archive, write_archive};
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::instruction::Instruction;
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};

fn source(owner: &str, result: i64) -> VbcModule {
    let ast = Parser::new(&format!(
        "module {owner}; public type Counter is {{ value: Int }}; \
         implement Counter {{ public fn value(&self) -> Int {{ self.value }} \
         public fn empty(&self) -> Unit {{}} }} \
         public fn original() -> Int {{ {result} }} \
         public fn later() -> Int {{ original() + 5 }} \
         public fn latest() -> Int {{ later() + 1 }}"
    ))
    .parse_module()
    .expect("parse archive producer");
    VbcCodegen::with_config(CodegenConfig::new(owner))
        .compile_module(&ast)
        .expect("compile archive producer")
}

fn archive(modules: &[VbcModule]) -> VbcArchive {
    let mut builder = ArchiveBuilder::new();
    for module in modules {
        builder.add_module(&module.name, module, &[]).unwrap();
    }
    let mut bytes = List::new();
    write_archive(&builder.finish(), &mut bytes).expect("encode archive");
    read_archive(std::io::Cursor::new(bytes.as_slice())).expect("decode archive")
}

fn cache(archive: &VbcArchive) -> ArchiveCtxCache<'_> {
    let cache = ArchiveCtxCache::new(archive);
    // This synthetic archive owns its graph; the process's embedded stdlib
    // graph is unrelated and must not participate in these controls.
    assert!(cache.graph.set(SymbolGraph::build(archive)).is_ok());
    cache
}

fn primary(cache: &ArchiveCtxCache<'_>, body: &str, offset: u32) -> VbcCodegen {
    let ast = Parser::new(body)
        .parse_module()
        .expect("parse archive consumer");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    *codegen.next_func_id_mut() += offset;
    let (modules, _) = cache
        .apply_lazy_with_types(&mut codegen, &ast, &[])
        .expect("valid archive");
    assert!(modules > 0, "primary must import the real archive");
    codegen
}

fn id(codegen: &mut VbcCodegen, name: &str) -> FunctionId {
    codegen.ctx_mut().lookup_function(name).expect(name).id
}

fn supplement(cache: &ArchiveCtxCache<'_>, codegen: &mut VbcCodegen, name: &str) {
    assert!(
        codegen.ctx_mut().lookup_function(name).is_none(),
        "new requested name {name}"
    );
    // A new name may refer to a body already copied by an earlier wave.
    // Registration, stable identity and execution are the success oracles.
    cache
        .apply_lazy_supplemental(codegen, [name.to_owned()].into_iter().collect())
        .expect("valid archive");
    assert!(
        codegen.ctx_mut().lookup_function(name).is_some(),
        "requested declaration {name}"
    );
}

fn finish(codegen: &mut VbcCodegen) -> VbcModule {
    let module = codegen
        .finalize_module_from_state()
        .expect("finalize imported bodies");
    verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).expect("encode merged consumer"),
    )
    .expect("decode merged consumer")
}

fn function(module: &VbcModule, id: FunctionId) -> &FunctionDescriptor {
    let matches: List<_> = module.functions.iter().filter(|f| f.id == id).collect();
    assert_eq!(
        matches.len(),
        1,
        "consumer ID must have exactly one body: {id:?}"
    );
    assert!(
        matches[0].has_source_body,
        "source body became a generated stub: {id:?}"
    );
    matches[0]
}

fn wire_id(module: &VbcModule, name: &str) -> FunctionId {
    let matches: List<_> = module
        .functions
        .iter()
        .filter(|function| module.get_string(function.name) == Some(name))
        .collect();
    assert_eq!(matches.len(), 1, "exact serialized declaration: {name}");
    matches[0].id
}

fn call_targets(module: &VbcModule, name: &str) -> List<u32> {
    let body = function(module, wire_id(module, name));
    let start = body.bytecode_offset as usize;
    verum_vbc::bytecode::decode_instructions(
        &module.bytecode[start..start + body.bytecode_length as usize],
    )
    .expect("decode merged body")
    .iter()
    .filter_map(|instruction| match instruction {
        Instruction::Call { func_id, .. } | Instruction::TailCall { func_id, .. } => Some(*func_id),
        _ => None,
    })
    .collect()
}

fn assert_result(module: &VbcModule, name: &str, expected: i64) {
    // Final serialization assigns contiguous IDs. Keep registration identity
    // checks before this boundary, then resolve the exact declaration anew.
    let id = wire_id(module, name);
    function(module, id);
    let result = verum_vbc::interpreter::Interpreter::new(Shared::new(module.clone()).into_arc())
        .execute_function(id)
        .expect("execute imported source body");
    assert_eq!(
        result.try_as_i64(),
        Some(expected),
        "wrong declaration result for {id:?}"
    );
}

#[test]
fn supplemental_registration_preserves_primary_qualified_and_bare_ids() {
    let archive = archive(&[source("alpha", 37)]);
    let cache = cache(&archive);
    let mut codegen = primary(&cache, "fn main() -> Int { original() }", 0);
    let original = id(&mut codegen, "alpha.original");
    assert_eq!(id(&mut codegen, "original"), original);
    supplement(&cache, &mut codegen, "alpha.later");
    assert_eq!(id(&mut codegen, "alpha.original"), original);
    assert_eq!(id(&mut codegen, "original"), original);
    assert_ne!(id(&mut codegen, "alpha.later"), original);
    let module = finish(&mut codegen);
    assert_result(&module, "alpha.original", 37);
    assert_result(&module, "alpha.later", 42);
}

#[test]
fn a_new_body_calls_the_original_consumer_id() {
    let archive = archive(&[source("alpha", 37)]);
    let cache = cache(&archive);
    let mut codegen = primary(&cache, "fn main() -> Int { original() }", 0);
    let original = id(&mut codegen, "alpha.original");
    supplement(&cache, &mut codegen, "alpha.later");
    assert_ne!(id(&mut codegen, "alpha.later"), original);
    let module = finish(&mut codegen);
    assert!(
        call_targets(&module, "alpha.later").contains(&wire_id(&module, "alpha.original").0),
        "local call lost its existing body identity"
    );
    assert_result(&module, "alpha.later", 42);
}

#[test]
fn declared_method_aliases_and_real_empty_bodies_survive_supplemental_load() {
    let producer = source("alpha", 37);
    for selector in ["alpha.Counter.value", "alpha.Counter.empty"] {
        let method = function(&producer, wire_id(&producer, selector));
        let parent = method.parent_type.expect("declared method owner");
        let ty = producer
            .types
            .iter()
            .find(|ty| ty.id == parent)
            .expect("receiver");
        assert_eq!(
            producer.get_string(ty.name).unwrap().rsplit('.').next(),
            Some("Counter")
        );
    }
    let archive = archive(&[producer]);
    let cache = cache(&archive);
    let mut codegen = primary(
        &cache,
        "fn main(counter: &Counter) -> Int { counter.empty(); counter.value() + original() }",
        0,
    );
    let names = ["Counter.value", "Counter.empty"];
    let original: List<_> = names
        .iter()
        .map(|name| id(&mut codegen, &format!("alpha.{name}")))
        .collect();
    // The syntax names a variable (`counter.value`). Only the post-check
    // request supplies the dispatch spelling (`Counter.value`). It must
    // reuse the primary import's body even across another supplemental wave.
    cache
        .apply_lazy_supplemental(
            &mut codegen,
            names.iter().map(|name| name.to_string()).collect(),
        )
        .expect("register typed method selectors");
    for (name, original) in names.iter().zip(original.iter()) {
        assert_eq!(id(&mut codegen, name), *original);
    }
    supplement(&cache, &mut codegen, "alpha.later");
    for (name, original) in names.iter().zip(original.iter()) {
        assert_eq!(id(&mut codegen, &format!("alpha.{name}")), *original);
        assert_eq!(id(&mut codegen, name), *original);
    }
    let module = finish(&mut codegen);
    for name in names {
        function(&module, wire_id(&module, &format!("alpha.{name}")));
    }
}

#[test]
fn supplemental_method_selector_does_not_authorize_a_module_function() {
    let ast = Parser::new("module alpha.Counter; public fn value() -> Int { 42 }")
        .parse_module()
        .expect("free function in a module named like a receiver");
    let producer = VbcCodegen::with_config(CodegenConfig::new("alpha.Counter"))
        .compile_module(&ast)
        .expect("free function producer");
    let archive = archive(&[producer]);
    let cache = cache(&archive);
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    cache
        .apply_lazy_supplemental(
            &mut codegen,
            ["Counter.value", "alpha.Counter.value"]
                .into_iter()
                .map(str::to_owned)
                .collect(),
        )
        .expect("free function still reachable");
    assert!(
        codegen
            .ctx_mut()
            .lookup_function("alpha.Counter.value")
            .is_some()
    );
    assert!(codegen.ctx_mut().lookup_function("Counter.value").is_none());
}

#[test]
fn supplemental_method_selectors_require_one_receiver_owner() {
    for reverse in [false, true] {
        let mut modules = List::from_iter([source("alpha", 37), source("beta", 99)]);
        if reverse {
            modules.reverse();
        }
        let archive = archive(&modules);
        let cache = cache(&archive);
        let mut codegen = primary(&cache, "fn main() -> Int { original() }", 0);
        cache
            .apply_lazy_supplemental(
                &mut codegen,
                ["Counter.value", "alpha.Counter.value", "beta.Counter.value"]
                    .into_iter()
                    .map(str::to_owned)
                    .collect(),
            )
            .expect("distinct receiver owners");
        assert_ne!(
            id(&mut codegen, "alpha.Counter.value"),
            id(&mut codegen, "beta.Counter.value")
        );
        assert!(codegen.ctx_mut().lookup_function("Counter.value").is_none());
    }
}

#[test]
fn same_leaf_foreign_functions_remain_distinct_in_both_archive_orders() {
    for reverse in [false, true] {
        let mut modules = List::from_iter([source("alpha", 37), source("beta", 99)]);
        if reverse {
            modules.reverse();
        }
        let archive = archive(&modules);
        let cache = cache(&archive);
        let mut codegen = primary(&cache, "fn main() -> Int { original() }", 0);
        let alpha = id(&mut codegen, "alpha.original");
        let beta = id(&mut codegen, "beta.original");
        assert_ne!(alpha, beta);
        supplement(&cache, &mut codegen, "alpha.later");
        assert_eq!(id(&mut codegen, "alpha.original"), alpha);
        assert_eq!(id(&mut codegen, "beta.original"), beta);
        let module = finish(&mut codegen);
        assert_result(&module, "alpha.original", 37);
        assert_result(&module, "beta.original", 99);
    }
}

#[test]
fn later_supplemental_waves_reuse_the_same_call_closure() {
    let archive = archive(&[source("alpha", 37)]);
    let cache = cache(&archive);
    let mut codegen = primary(&cache, "fn main() -> Int { original() }", 0);
    let original = id(&mut codegen, "alpha.original");
    supplement(&cache, &mut codegen, "alpha.later");
    let later = id(&mut codegen, "alpha.later");
    supplement(&cache, &mut codegen, "alpha.latest");
    assert_eq!(id(&mut codegen, "alpha.original"), original);
    assert_eq!(id(&mut codegen, "alpha.later"), later);
    assert_ne!(id(&mut codegen, "alpha.latest"), later);
    let next = *codegen.next_func_id_mut();
    assert_eq!(
        cache
            .apply_lazy_supplemental(
                &mut codegen,
                ["alpha.latest".to_owned()].into_iter().collect()
            )
            .expect("valid archive"),
        0
    );
    assert_eq!(*codegen.next_func_id_mut(), next);
    let module = finish(&mut codegen);
    assert!(call_targets(&module, "alpha.latest").contains(&wire_id(&module, "alpha.later").0));
    assert_result(&module, "alpha.latest", 43);
}

#[test]
fn a_new_compilation_epoch_does_not_reuse_previous_consumer_ids() {
    let archive = archive(&[source("alpha", 37)]);
    let cache = cache(&archive);
    let mut originals = List::new();
    for offset in [0, 1000] {
        let mut codegen = primary(&cache, "fn main() -> Int { original() }", offset);
        let original = id(&mut codegen, "alpha.original");
        originals.push(original);
        supplement(&cache, &mut codegen, "alpha.later");
        assert_eq!(id(&mut codegen, "alpha.original"), original);
        assert_ne!(id(&mut codegen, "alpha.later"), original);
        let module = finish(&mut codegen);
        assert!(
            call_targets(&module, "alpha.later").contains(&wire_id(&module, "alpha.original").0)
        );
        assert_result(&module, "alpha.later", 42);
    }
    assert_ne!(
        originals[0], originals[1],
        "new consumer allocation space must be respected"
    );
}

#[test]
fn interleaved_compilations_keep_their_own_function_ids_and_bodies() {
    let archive = archive(&[source("alpha", 37)]);
    let cache = cache(&archive);
    let mut first = primary(&cache, "fn main() -> Int { original() }", 0);
    let first_original = id(&mut first, "alpha.original");
    let mut second = primary(&cache, "fn main() -> Int { original() }", 1000);
    let second_original = id(&mut second, "alpha.original");
    assert_ne!(first_original, second_original);

    supplement(&cache, &mut first, "alpha.later");
    supplement(&cache, &mut second, "alpha.later");
    assert_eq!(id(&mut first, "alpha.original"), first_original);
    assert_eq!(id(&mut second, "alpha.original"), second_original);
    assert_ne!(
        id(&mut first, "alpha.later"),
        id(&mut second, "alpha.later")
    );
    for codegen in [&mut first, &mut second] {
        let module = finish(codegen);
        assert!(
            call_targets(&module, "alpha.later").contains(&wire_id(&module, "alpha.original").0)
        );
        assert_result(&module, "alpha.original", 37);
        assert_result(&module, "alpha.later", 42);
    }
}

#[test]
fn a_later_name_registration_preserves_remapped_nominal_signatures() {
    use verum_vbc::types::TypeRef;

    let ast = Parser::new(
        "module alpha; public type Parcel is { value: Int }; \
         public fn original() -> Int { 37 } \
         public fn make() -> Parcel { Parcel { value: 37 } } \
         public fn echo(value: Parcel) -> Parcel { value }",
    )
    .parse_module()
    .expect("parse nominal archive producer");
    let producer = VbcCodegen::with_config(CodegenConfig::new("alpha"))
        .compile_module(&ast)
        .expect("compile nominal archive producer");
    let source_type = producer
        .types
        .iter()
        .find(|ty| producer.get_string(ty.name) == Some("Parcel"))
        .expect("declared producer Parcel")
        .id;
    let archive = archive(&[producer]);
    let cache = cache(&archive);
    let consumer = Parser::new("fn main() -> Int { original() }")
        .parse_module()
        .expect("parse nominal consumer");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    // Import an unrelated declared record first, so consumer IDs cannot
    // accidentally equal the archive-local Parcel ID.
    codegen.import_archive_module_types(&source("occupier", 99));
    let (modules, _) = cache
        .apply_lazy_with_types(&mut codegen, &consumer, &[])
        .expect("valid archive");
    assert!(modules > 0);
    supplement(&cache, &mut codegen, "alpha.make");
    let expected = codegen
        .ctx_mut()
        .lookup_function("alpha.make")
        .expect("first supplemental nominal return")
        .return_type
        .clone()
        .expect("declared return type");
    assert_ne!(
        expected,
        TypeRef::Concrete(source_type),
        "fixture must shift the nominal ID"
    );
    assert!(codegen.ctx_mut().lookup_function("alpha.echo").is_none());

    // The later wave can reach an owner already admitted by an earlier
    // request. New names and signatures still need consumer IDs.
    cache
        .apply_lazy_supplemental(
            &mut codegen,
            ["alpha.echo".to_owned()].into_iter().collect(),
        )
        .expect("valid archive");
    for name in ["alpha.make", "make", "alpha.echo", "echo"] {
        let info = codegen.ctx_mut().lookup_function(name).expect(name);
        assert_eq!(
            info.return_type.as_ref(),
            Some(&expected),
            "return owner for {name}"
        );
    }
    let echo = id(&mut codegen, "alpha.echo");
    assert_eq!(
        codegen
            .ctx_mut()
            .archive_fn_param_types
            .get(&echo.0)
            .map(|params| params.as_slice()),
        Some(&[expected][..]),
        "parameter owner for alpha.echo"
    );
}

#[test]
fn resetting_the_same_codegen_starts_a_new_archive_identity_space() {
    let archive = archive(&[source("alpha", 37)]);
    let cache = cache(&archive);
    let mut codegen = primary(&cache, "fn main() -> Int { original() }", 0);
    let previous = id(&mut codegen, "alpha.original");
    supplement(&cache, &mut codegen, "alpha.later");
    assert_result(&finish(&mut codegen), "alpha.later", 42);

    let reset = Parser::new("fn reset_marker() -> Int { 0 }")
        .parse_module()
        .expect("parse reset boundary");
    codegen
        .compile_module(&reset)
        .expect("reset and compile a new module");
    assert!(
        codegen
            .ctx_mut()
            .lookup_function("alpha.original")
            .is_none()
    );
    *codegen.next_func_id_mut() += 1000;
    let consumer = Parser::new("fn main() -> Int { original() }")
        .parse_module()
        .expect("parse new consumer");
    let (modules, _) = cache
        .apply_lazy_with_types(&mut codegen, &consumer, &[])
        .expect("valid archive");
    assert!(modules > 0);
    let current = id(&mut codegen, "alpha.original");
    assert!(current.0 >= 1000, "reset must use the new allocator space");
    assert_ne!(current, previous);
    supplement(&cache, &mut codegen, "alpha.later");
    assert_eq!(id(&mut codegen, "alpha.original"), current);
    assert_result(&finish(&mut codegen), "alpha.later", 42);
}

// T6624. Turn one local, nullary Int call in a real producer into a named
// archive reference. Keep the other declarations and their local IDs intact.
fn with_external_call(target: &str, external: u32) -> VbcModule {
    use verum_vbc::bytecode::{decode_instructions, encode_instructions};

    let mut module = source("alpha", 37);
    let caller = wire_id(&module, "alpha.latest");
    let callee = wire_id(&module, "alpha.later");
    let descriptor = function(&module, caller);
    let start = descriptor.bytecode_offset as usize;
    let end = start + descriptor.bytecode_length as usize;
    let mut body = decode_instructions(&module.bytecode[start..end]).unwrap();
    let mut changed = 0;
    for instruction in &mut body {
        if let Instruction::Call { func_id, .. } = instruction {
            assert_eq!(*func_id, callee.0);
            *func_id = external;
            changed += 1;
        }
    }
    assert_eq!(changed, 1);
    let offset = module.bytecode.len();
    encode_instructions(&body, &mut module.bytecode);
    let length = module.bytecode.len() - offset;
    let descriptor = module.get_function_mut(caller).unwrap();
    descriptor.bytecode_offset = offset.try_into().unwrap();
    descriptor.bytecode_length = length.try_into().unwrap();
    descriptor.instructions = None;
    let name = module.intern_string(target);
    module
        .external_function_names
        .push((FunctionId(external), name));
    module
}

#[test]
fn supplemental_cross_entry_calls_keep_the_exact_owner_in_either_order() {
    for reverse in [false, true] {
        let alpha = with_external_call("beta.later", verum_vbc::stub_ranges::STAGE3_BASE);
        let mut producers = [alpha, source("beta", 99)];
        if reverse {
            producers.reverse();
        }
        let archive = archive(&producers);
        let cache = cache(&archive);
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
        supplement(&cache, &mut codegen, "alpha.original");
        let original = id(&mut codegen, "alpha.original");
        let preference = codegen.ctx_mut().prefer_existing_functions;
        let watermark = codegen.archive_merged_fn_watermark;
        supplement(&cache, &mut codegen, "alpha.latest");
        assert_eq!(codegen.ctx_mut().prefer_existing_functions, preference);
        assert_eq!(codegen.archive_merged_fn_watermark, watermark);
        assert_eq!(id(&mut codegen, "alpha.original"), original);
        assert_eq!(id(&mut codegen, "original"), original);
        let module = finish(&mut codegen);
        assert!(call_targets(&module, "alpha.latest").contains(&wire_id(&module, "beta.later").0));
        assert_result(&module, "alpha.original", 37);
        assert_result(&module, "alpha.latest", 105);
    }
}

#[test]
fn a_dead_sibling_does_not_import_its_unresolved_calls_but_a_live_one_fails() {
    use verum_vbc::{VbcError, stub_ranges::STAGE1_BASE, validate::validate_module};

    let archive = archive(&[with_external_call("absent.Counter.make", STAGE1_BASE)]);
    let cache = cache(&archive);
    let mut live = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    supplement(&cache, &mut live, "alpha.latest");
    let module = live
        .finalize_module_from_state()
        .expect("assemble unresolved import");
    let err = validate_module(&module).expect_err("a live missing call cannot be admitted");
    let missing = |err: &VbcError| matches!(err, VbcError::InvalidFunctionId(_));
    assert!(
        missing(&err)
            || matches!(&err, VbcError::MultipleErrors(errors) if errors.iter().any(missing)),
        "{err:?}"
    );

    let mut dead = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    supplement(&cache, &mut dead, "alpha.later");
    let module = finish(&mut dead);
    validate_module(&module).expect("no reference from an unrelated declaration");
    assert_result(&module, "alpha.later", 42);
}
