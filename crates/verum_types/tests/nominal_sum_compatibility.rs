//! Inspecting a sum's cases must not erase its declared identity at a value boundary.
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

#[test]
fn alias_resolution_stops_at_nominal_identity_and_rejects_cycles() {
    use verum_ast::{Ident, Span, ty::Path};
    use verum_types::{Type, context::TypeContext};
    let named = |name: &str| Type::Named {
        path: Path::single(Ident::new(name, Span::default())),
        args: List::new(),
    };
    let mut context = TypeContext::new();
    context.define_type("owner.First", Type::Variant(Default::default()));
    context.define_alias("Alias", named("owner.First"));
    context.define_alias("AnotherAlias", named("Alias"));
    assert!(context.resolve_alias("owner.First").is_none());
    assert_eq!(context.resolve_alias("Alias"), Some(&named("owner.First")));
    assert_eq!(
        context.resolve_alias("AnotherAlias"),
        Some(&named("owner.First"))
    );
    context.define_alias("CycleA", named("CycleB"));
    context.define_alias("CycleB", named("CycleA"));
    assert!(context.resolve_alias("CycleA").is_none());
}

fn errors(source: &str) -> List<Text> {
    let module = Parser::new(source).parse_module().expect("source grammar");
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    let mut errors: List<Text> = checker
        .prepare_module_declarations(&module)
        .into_iter()
        .map(|error| format!("{error:?}").into())
        .collect();
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("{error:?}").into());
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors
}

const SUMS: &str = "type First<T> is Take(T) | Skip; type Second<T> is Take(T) | Skip;";

#[test]
fn nested_case_payloads_distinguish_sums_with_identical_cases() {
    let declarations = format!("{SUMS}
        type Packet is Single(First<Int>) | Pair(First<Int>, Bool) | Named {{ public value: First<Int> }};");
    for result in ["First<Int>", "Second<Int>"] {
        let found = errors(&format!("{declarations} fn extract(p:Packet)->{result} {{
            match p {{ Packet.Single(v)=>v, Packet.Pair(v,_)=>v, Packet.Named {{value}}=>value }}
        }}"));
        if result == "First<Int>" {
            assert!(found.is_empty(), "{found:?}");
        } else {
            assert!(found.iter().any(|error| error.contains("Mismatch")), "{found:?}");
        }
    }
}

#[test]
fn a_nested_nominal_payload_keeps_the_polarity_of_its_recursive_parameter() {
    for (field, allowed) in [("fn(Int)->T", true), ("fn(T)->Int", false)] {
        let source = format!("type Hidden<T> is Store({field});
            type Layer<T> is Child(Hidden<T>); type Recursive is Carry(Layer<Recursive>);");
        let found = errors(&source);
        if allowed {
            assert!(found.is_empty(), "{found:?}");
        } else {
            assert!(found.iter().any(|error| error.contains("PositivityViolation")), "{found:?}");
        }
    }
    let repeated = errors("type Chain<T> is End | Link(T, Chain<T>);
        type Tree is Leaf | Branch(Chain<Tree>);");
    assert!(repeated.is_empty(), "{repeated:?}");
    let expanding = errors("type Spiral<T> is Done | Turn(Spiral<(T,T)>);
        type Tree is Leaf | Branch(Spiral<Tree>);");
    assert!(expanding.iter().any(|error| error.contains("RecursionLimit")), "{expanding:?}");
}

#[test]
fn explicit_call_arguments_select_the_declared_sum_implementation() {
    let declarations = format!("{SUMS}
        type Marked is protocol {{}};
        implement Marked for First<Int> {{}}
        type Alias<T> is First<T>;
        fn require<T:Marked>(value:&T)->Int {{ 1 }}
        type Reader is {{ number:Int }};
        implement Reader {{ fn read<T:Marked>(&self, value:&T)->Int {{ 1 }} }}");
    for expression in ["require<First<Int>>(value)", "require<Alias<Int>>(value)", "reader.read<First<Int>>(value)"] {
        let found = errors(&format!("{declarations} fn probe(reader:Reader, value:&First<Int>)->Int {{ {expression} }}"));
        assert!(found.is_empty(), "{expression}: {found:?}");
    }
    for expression in ["require<Second<Int>>(value)", "reader.read<Second<Int>>(value)"] {
        let found = errors(&format!("{declarations} fn probe(reader:Reader, value:&Second<Int>)->Int {{ {expression} }}"));
        assert!(found.iter().any(|error| error.contains("Marked")), "{expression}: {found:?}");
    }
    let found = errors(&format!("{declarations} fn probe(value:&Second<Int>)->Int {{ require<First<Int>>(value) }}"));
    assert!(found.iter().any(|error| error.contains("Mismatch")), "{found:?}");
}

#[test]
fn matching_cases_do_not_identify_distinct_sums() {
    for body in [
        "fn convert(value:First<Int>)->Second<Int> {value}",
        "fn convert(value:First<Int>) {let other:Second<Int> = value;}",
        "fn convert(value:&First<Int>)->&Second<Int> {value}",
        "fn convert(value:fn()->First<Int>)->fn()->Second<Int> {value}",
        "fn convert(value:(First<Int>,Bool))->(Second<Int>,Bool) {value}",
    ] {
        let source = format!("{SUMS} {body}");
        let errors = errors(&source);
        assert!(
            errors.iter().any(|error| error.contains("Mismatch")),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn partially_overlapping_cases_do_not_authorize_nominal_conversion() {
    let source =
        "type First is A | B; type Second is A | B | C; fn convert(value:First)->Second {value}";
    let errors = errors(source);
    assert!(
        errors.iter().any(|error| error.contains("Mismatch")),
        "{errors:?}"
    );
}

#[test]
fn aliases_and_declared_case_inspection_preserve_identity() {
    for body in [
        "type Alias<T> is First<T>; fn convert(value:First<Int>)->Alias<Int> {value}",
        "type Alias<T> is First<T>; fn convert(value:Alias<Int>)->First<Int> {value}",
        "fn make()->First<Int> {First.Take(7)} fn inspect(value:First<Int>)->Int {match value {First.Take(n)=>n, First.Skip=>0}}",
        "fn convert(value:fn()->First<Int>)->fn()->First<Int> {value}",
    ] {
        let source = format!("{SUMS} {body}");
        let errors = errors(&source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}
