//! Named archive mounts select the declared owner, never a same-named sibling.
#![cfg(feature = "codegen")]

use verum_common::Text;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn provider(owner: &str, source: &str) -> VbcModule {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut producer = VbcCodegen::with_config(CodegenConfig::new(owner));
    let module = producer.compile_module(&ast).unwrap();
    deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap()
}

fn consumer(libraries: &[&VbcModule], source: &str) -> Result<VbcModule, Text> {
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("app"));
    cg.initialize();
    for lib in libraries {
        cg.import_archive_module_types(lib);
        cg.check_source_declaration_error().map_err(|e| Text::from(e.to_string()))?;
    }
    let app = Parser::new(source).parse_module().unwrap();
    cg.collect_unit_declarations(&[&app]).map_err(|e| Text::from(e.to_string()))?;
    cg.compile_unit_items(&[&app], ItemFailurePolicy::Strict).map_err(|e| Text::from(e.to_string()))?;
    cg.finalize_module().map_err(|e| Text::from(e.to_string()))
}

fn execute(module: VbcModule) -> i64 {
    let module = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    let entry = module.find_function_by_name("app.probe").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    vm.execute_function(entry).unwrap().try_as_i64().unwrap()
}

#[test]
fn named_mount_uses_the_declaring_sum_in_both_orders() {
    let first = provider("alpha", "module alpha; public type Mark is Cold | Warm;");
    let second = provider("beta", "module beta; public type Mark is Warm | Cold;");
    for libs in [[&first, &second], [&second, &first]] {
        let image = consumer(&libs, "module app;
            mount alpha.{Mark, Warm as Selected};
            fn probe() -> Int {
                let value: Mark = Selected;
                match value { Mark.Warm => 73, _ => 0 }
            }").unwrap();
        assert_eq!(execute(image), 73);
    }
}

#[test]
fn wrong_case_does_not_take_the_selected_arm() {
    let first = provider("alpha", "module alpha; public type Mark is Cold | Warm;");
    let image = consumer(&[&first], "module app;
        mount alpha.{Mark, Cold};
        fn probe() -> Int {
            let value: Mark = Cold;
            match value { Mark.Warm => 73, _ => 0 }
        }").unwrap();
    assert_eq!(execute(image), 0);
}

#[test]
fn constructor_visibility_is_inherited_from_the_declared_type() {
    let secret = provider("alpha", "module alpha; type Secret is Hidden | Other;");
    let reason = consumer(&[&secret], "module app;
        mount alpha.Hidden;
        fn probe() -> Int { let value = Hidden; 73 }").unwrap_err();
    assert!(reason.contains("inaccessible") && reason.contains("Hidden"), "{reason}");
}

#[test]
fn two_sums_in_one_module_do_not_give_a_unique_constructor() {
    let both = provider("alpha", "module alpha;
        public type Left is Many | One;
        public type Right is One | Several;");
    let reason = consumer(&[&both], "module app;
        mount alpha.One;
        fn probe() -> Int { let value = One; 73 }").unwrap_err();
    assert!(reason.contains("ambiguous") && reason.contains("One"), "{reason}");
}


#[test]
fn payload_constructor_alias_keeps_the_declaring_sum() {
    let channel = provider("alpha", "module alpha; public type Event is Idle | Number(Int);");
    let image = consumer(&[&channel], "module app;
        mount alpha.{Event, Number as Emit};
        fn probe() -> Int {
            let value: Event = Emit(73);
            match value { Event.Number(n) => n, _ => 0 }
        }").unwrap();
    assert_eq!(execute(image), 73);
}

#[test]
fn changed_tag_cannot_publish_a_different_case() {
    let mut altered = provider("alpha", "module alpha; public type Mark is Cold | Warm;");
    let index = altered.types.iter().position(|ty| altered.get_string(ty.name) == Some("Mark")).unwrap();
    let ty = &mut altered.types[index];
    assert_eq!(ty.variants.len(), 2);
    ty.variants[0].tag = 1;
    ty.variants[1].tag = 0;
    let reason = consumer(&[&altered], "module app;
        mount alpha.{Mark, Cold};
        fn probe() -> Int { let value: Mark = Cold; 73 }").unwrap_err();
    assert!(reason.contains("variant"), "{reason}");
}
