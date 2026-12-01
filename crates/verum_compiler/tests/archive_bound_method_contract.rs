use verum_common::{List, Shared, Text};
use verum_compiler::archive_metadata::archive_to_core_metadata;
use verum_fast_parser::Parser;
use verum_types::TypeChecker;
use verum_vbc::{
    archive::{ArchiveBuilder, read_archive, write_archive},
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    serialize::serialize_module,
};

#[test]
fn restored_instance_methods_keep_their_callable_contract() {
    let owner = "core.bound_methods";
    let api = "module core.bound_methods;
        public type Counter is { public n: Int };
        async fn delayed() -> Int { 4 }
        implement Counter {
            public pure fn read(&self, x: Int) -> Int { self.n + x }
            public fn observed(&self, x: Int) -> Int { self.n + x }
            public async fn fetch(&self, x: Int) -> Int { x + delayed().await }
        }";
    let ast = Parser::new(api).parse_module().unwrap();
    let image = VbcCodegen::with_config(CodegenConfig::new(owner)).compile_module(&ast).unwrap();
    let restored = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    let mut builder = ArchiveBuilder::new();
    builder.add_module(owner, &restored, &[]).unwrap();
    let mut bytes = List::new();
    write_archive(&builder.finish(), &mut bytes).unwrap();
    let archive = read_archive(std::io::Cursor::new(bytes.as_slice())).unwrap();
    let md = Shared::new(archive_to_core_metadata(&archive).unwrap()).into_arc();
    for (name, expected_type, valid) in [
        ("read", "fn(Int) -> Int", true),
        ("fetch", "async fn(Int) -> Int", true),
        ("fetch", "fn(Int) -> Int", false),
        ("read", "fn(Bool) -> Bool", false),
        ("observed", "async fn(Int) -> Int", true),
        ("observed", "fn(Int) -> Int", false),
    ] {
        let client = Parser::new(&format!(
            "mount {owner}.Counter; fn stored(x: Counter) -> {expected_type} {{ x.{name} }}"
        )).parse_module().unwrap();
        let mut checker = TypeChecker::new_with_core(md.clone());
        checker.register_primitives();
        checker.set_current_cog("consumer");
        checker.set_current_module_path("consumer.main");
        let mut registry = verum_modules::ModuleRegistry::new();
        registry.register(verum_modules::ModuleInfo::new(
            verum_modules::ModuleId::new(0), verum_modules::ModulePath::from_str(owner),
            Parser::new("").parse_module().unwrap(), verum_ast::FileId::new(0), Text::new(),
        ));
        checker.set_module_registry_direct(registry);
        checker.register_stdlib_types_for_module(&client);
        let mut errors = checker.prepare_module_declarations(&client);
        errors.extend(client.items.iter().filter_map(|item| checker.check_item(item).err()));
        errors.extend(checker.take_deferred_errors());
        let diagnostics: List<_> = errors.into_iter().map(|e| e.to_string()).chain(
            checker.diagnostics().iter().filter(|d| d.is_error()).map(|d| d.message().to_string()),
        ).collect();
        assert_eq!(diagnostics.is_empty(), valid, "{name} as {expected_type}: {diagnostics:?}");
        if !valid {
            assert!(diagnostics.iter().any(|e| e.contains("mismatch") || e.contains("expected")), "{diagnostics:?}");
        }
    }
}
