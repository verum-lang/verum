//! Indexing must use the same declared Deref target for types and storage.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::Interpreter;

#[path = "fixtures/canonical_deref.rs"]
mod canonical_deref;
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

const ENV: &str = r#"
module index_projection;
mount core.base.protocols.{Deref, DerefMut};
type Guard<T> is { marker: Int, value: T };
implement<T> Deref for Guard<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.value }
}
implement<T> DerefMut for Guard<T> {
    fn deref_mut(&mut self) -> &mut T { &mut self.value }
}
type Cell is { padding: Int, value: Int };
"#;

fn compile(body: &str) -> Result<verum_vbc::VbcModule, verum_vbc::codegen::CodegenError> {
    let source = format!("{ENV}\n{body}");
    let ast = Parser::new(&source).parse_module().expect("source grammar");
    canonical_deref::compile(CodegenConfig::new("index_projection"), &ast)
}

fn value(body: &str, expected: i64) {
    execute(
        compile(body).expect("declared index projection compiles"),
        expected,
    );
}

fn execute(module: verum_vbc::VbcModule, expected: i64) {
    let bytes = verum_vbc::serialize::serialize_module(&module).expect("serialize");
    let module = verum_vbc::deserialize::deserialize_module(&bytes).expect("deserialize");
    let entry = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|name| name.ends_with(".probe"))
        })
        .expect("probe")
        .id;
    let result = Interpreter::new(Arc::new(module))
        .execute_function(entry)
        .expect("execute");
    assert!(result.is_int(), "expected Int, got {result:?}");
    assert_eq!(result.as_i64(), expected);
}

#[test]
fn explicit_generic_dereferences_keep_the_selected_projection_after_mono() {
    use verum_vbc::mono::{MonoPhaseConfig, MonomorphizationPhase, program_instantiations};
    use verum_vbc::reachability::analyze_with_roots;

    let image = compile(
        r#"
type Other<T> is { value: T };
implement<T> Deref for Other<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.value }
}
implement<T> DerefMut for Other<T> {
    fn deref_mut(&mut self) -> &mut T { &mut self.value }
}
type Outcome<T> is Hit(T) | Miss;
fn probe() -> Int {
    let outcome: Outcome<Guard<Int>> = Hit(Guard { marker: 99, value: 3 });
    match outcome {
        Hit(mut guard) => { *guard = 7; *guard },
        Miss => 0,
    }
}
fn main() -> Int { probe() }
"#,
    )
    .unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    let graph = program_instantiations(&decoded, Some("index_projection.main")).unwrap();
    let mut phase = MonomorphizationPhase::new(MonoPhaseConfig {
        use_cache: false,
        use_stdlib: false,
        ..MonoPhaseConfig::default()
    });
    let linked = phase.execute(decoded, &graph).unwrap().module;
    let entry = linked.find_function_by_name("index_projection.main").unwrap();
    let reached = analyze_with_roots(&linked, &[entry.0]).unwrap();
    for method in ["deref", "deref_mut"] {
        let guard = format!("index_projection.Guard.{method}");
        let other = format!("index_projection.Other.{method}");
        let target = linked.find_function_by_name(&guard).unwrap();
        let other = linked.find_function_by_name(&other).unwrap();
        let selected = linked
            .specialized_function_id(target, &[verum_vbc::types::TypeRef::Concrete(
                verum_vbc::types::TypeId::INT,
            )])
            .expect("operator must retain the generic receiver application");
        assert!(reached.reachable_ids.contains(&selected.0));
        assert!(!reached.called_method_names.contains(method));
        assert!(!reached.reachable_ids.contains(&other.0));
        let both = analyze_with_roots(&linked, &[entry.0, other.0]).unwrap();
        assert!(both.reachable_ids.contains(&other.0));
    }
    execute(linked, 7);
}

#[test]
fn read_follows_the_declared_target_before_projecting_the_element_field() {
    value(
        r#"
fn probe() -> Int {
    let g: Guard<List<Cell>> = Guard { marker: 99, value: [Cell { padding: 3, value: 7 }] };
    g[0].value
}
"#,
        7,
    );
}

#[test]
fn borrowed_element_keeps_the_element_declaration() {
    value(
        r#"
fn probe() -> Int {
    let g: Guard<List<Cell>> = Guard { marker: 99, value: [Cell { padding: 3, value: 11 }] };
    let element = &g[0];
    element.value
}
"#,
        11,
    );
}

#[test]
fn writes_and_compound_writes_reach_the_same_collection() {
    value(
        r#"
fn probe() -> Int {
    let mut g: Guard<List<Int>> = Guard { marker: 99, value: [3, 5] };
    g[0] = 13;
    g[0] += 4;
    g.value[0] + g.marker
}
"#,
        116,
    );
}

#[test]
fn mutable_element_borrows_alias_the_projected_collection() {
    value(
        r#"
fn set(value: &mut Int) { *value = 19; }
fn probe() -> Int {
    let mut g: Guard<List<Int>> = Guard { marker: 99, value: [3] };
    set(&mut g[0]);
    g.value[0]
}
"#,
        19,
    );
}

#[test]
fn target_parameter_position_and_nested_wrappers_are_preserved() {
    value(
        r#"
type Pair<Noise, Item> is { noise: Noise, target: Item };
implement<Noise, Item> Deref for Pair<Noise, Item> {
    type Target = Item;
    fn deref(&self) -> &Item { &self.target }
}
fn probe() -> Int {
    let g: Pair<Bool, Guard<List<Cell>>> = Pair {
        noise: false,
        target: Guard { marker: 99, value: [Cell { padding: 3, value: 23 }] },
    };
    g[0].value
}
"#,
        23,
    );
}

#[test]
fn owned_reference_field_mutates_its_referent_without_replacing_the_entry() {
    value(
        r#"
type Entry is { current: &mut Cell };
type Nested is { entry: Entry };
implement Entry {
    fn replace(self, n: Int) { self.current.value = n; }
}
fn nested(owner: Nested) { owner.entry.current.value += 4; }
fn probe() -> Int {
    let mut cell = Cell { padding: 3, value: 5 };
    let entry = Entry { current: &mut cell };
    entry.replace(19);
    nested(Nested { entry: Entry { current: &mut cell } });
    cell.value
}
"#,
        23,
    );
}

#[test]
fn reference_fields_preserve_shared_paths_and_immutable_storage() {
    for body in [
        "type Entry is { current: &mut Cell }; fn probe(e: &Entry) { e.current.value = 9; }",
        "type Entry is { current: &Cell }; fn probe(e: Entry) { e.current.value = 9; }",
        "type Entry is { current: Cell }; fn probe(e: Entry) { e.current.value = 9; }",
        "type Entry is { current: &mut Cell }; fn probe(e: Entry, n: &mut Cell) { e.current = n; }",
        "type Entry is { current: &mut Cell }; type Holder is { entry: &Entry }; fn probe(h: Holder) { h.entry.current.value = 9; }",
    ] {
        let error = compile(body).err().expect("path must refuse mutation");
        assert!(error.to_string().contains("no declared mutable projection"), "{error}");
    }
}

#[test]
fn an_unrelated_generic_record_is_not_an_index_carrier() {
    let body = r#"
type Heap<T> is { marker: Int, value: T };
fn probe() -> Int { let g: Heap<List<Int>> = Heap { marker: 99, value: [1] }; g[0] }
"#;
    let error = compile(body)
    .err()
    .expect("foreign Heap spelling cannot supply an indexing declaration");
    assert!(error.to_string().contains("index"), "{error}");
    let source = format!("{ENV}\n{body}");
    let span = error.span.expect("index refusal identifies the receiver");
    assert_eq!(&source[span.start as usize..span.end as usize], "g");
    assert_eq!(span.start as usize, source.rfind("g[0]").unwrap());
}

#[test]
fn mutable_indexing_requires_a_mutable_projection() {
    let error = compile(
        r#"
type ReadOnly<T> is { value: T };
implement<T> Deref for ReadOnly<T> { type Target = T; fn deref(&self) -> &T { &self.value } }
fn probe() -> Int { let mut g: ReadOnly<List<Int>> = ReadOnly { value: [1] }; g[0] = 2; 0 }
"#,
    )
    .err()
    .expect("Deref does not authorize DerefMut");
    assert!(error.to_string().contains("index"), "{error}");
}

fn refuses(body: &str) {
    let error = compile(body).err().expect("invalid index must be rejected");
    assert!(error.to_string().contains("index"), "{error}");
}

#[test]
fn immutable_collection_reference_cannot_authorize_a_write() {
    refuses("fn probe(g: &List<Int>) { g[0] = 1; }");
}

#[test]
fn immutable_wrapper_reference_cannot_authorize_a_mutable_borrow() {
    refuses("fn probe(g: &Guard<List<Int>>) { let place = &mut g[0]; }");
}

#[test]
fn shared_ownership_does_not_authorize_mutable_deref() {
    refuses("fn probe(g: &mut Shared<List<Int>>) { g[0] = 1; }");
}

#[test]
fn an_index_method_requires_its_declared_concrete_key_type() {
    refuses(
        r#"
type Store is { value: Int };
implement Store { fn index(&self, key: Int) -> &Int { &self.value } }
fn probe() -> Int { let s: Store = Store { value: 1 }; s[true] }
"#,
    );
}

#[test]
fn borrowed_wrapper_reads_and_writes_preserve_the_receiver() {
    value(
        r#"
fn read(g: &Guard<List<Cell>>) -> Int { g[0].value }
fn write(g: &mut Guard<List<Cell>>) { g[0] = Cell { padding: 1, value: 31 }; }
fn probe() -> Int {
    let mut g: Guard<List<Cell>> = Guard { marker: 99, value: [Cell { padding: 3, value: 7 }] };
    write(&mut g);
    read(&g)
}
"#,
        31,
    );
}

#[test]
fn an_unavailable_parameter_declaration_is_not_reconstructed_from_an_erased_hint() {
    refuses(
        r#"
fn read(g: &Heap<List<Cell>>) -> Int { g[0].value }
fn probe() -> Int {
    let g: Heap<List<Cell>> = Heap.new([Cell { padding: 3, value: 37 }]);
    read(&g)
}
"#,
    );
}

#[test]
fn custom_index_methods_are_selected_before_deref() {
    value(
        r#"
type Store<T> is { marker: Int, value: T };
implement<T> Store<T> {
    fn index(&self, key: Int) -> &T { &self.value }
    fn index_mut(&mut self, key: Int) -> &mut T { &mut self.value }
}
fn probe() -> Int {
    let mut s: Store<Int> = Store { marker: 99, value: 3 };
    s[0] = 8;
    s[0] += 5;
    s[0] + s.marker
}
"#,
        112,
    );
}

#[test]
fn range_borrow_keeps_the_projected_collection_element_type() {
    value(
        r#"
fn probe() -> Int {
    let g: Guard<List<Cell>> = Guard { marker: 99, value: [Cell { padding: 3, value: 41 }] };
    let slice = &g[..];
    slice[0].value
}
"#,
        41,
    );
}

#[test]
fn inferred_collection_literals_keep_their_source_element_type() {
    value("fn probe() -> Int { let values = [3, 7]; values[1] }", 7);
}

fn with_memory_declarations(
    body: &str,
) -> Result<verum_vbc::VbcModule, verum_vbc::codegen::CodegenError> {
    use verum_vbc::codegen::ItemFailurePolicy;

    // The managed allocation operation needs the constructor's real generic
    // declaration to bind the payload. Compile only the consumer bodies.
    let memory = selected_stdlib::source_unit(
        "base/memory.vr", "Heap Shared SharedInner Heap<T>.new Heap<T>.as_ref Heap<T>.as_mut", 0,
    );
    let list = selected_stdlib::nominal_declaration("collections/list.vr", "List", 1);
    let source = format!("module projected;\nmount core.base.memory.{{Heap, Shared}};\n{body}");
    let client = Parser::new(&source).parse_module().expect("control grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("projected"));
    codegen.collect_unit_declarations(&[&memory, &list, &client])?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&[&client], ItemFailurePolicy::Strict)?;
    codegen.finalize_module_from_state()
}

#[test]
fn native_owned_carrier_uses_its_actual_stdlib_declaration() {
    execute(
        with_memory_declarations(
            r#"
type Cell is { padding: Int, value: Int };
fn read(g: &core.base.memory.Heap<List<Cell>>) -> Int { g[0].value }
fn probe() -> Int {
    let g: Heap<List<Cell>> = Heap.new([Cell { padding: 3, value: 37 }]);
    read(&g)
}
"#,
        )
        .expect("canonical Heap"),
        37,
    );
}

#[test]
fn actual_shared_declaration_does_not_authorize_mutable_deref() {
    let error = with_memory_declarations("fn probe(g: &mut Shared<List<Int>>) { g[0] = 1; }")
        .err()
        .expect("shared ownership grants no mutable projection");
    assert!(error.to_string().contains("index"), "{error}");
}

#[test]
fn range_index_uses_its_declared_cell_output() {
    let source = r#"
module core.base.iterator;
type Cell is { padding: Int, value: Int };
type Store is { cell: Cell };
implement Store {
    fn index(&self, range: Range<Int>) -> &Cell { &self.cell }
}
fn probe() -> Int {
    let store = Store { cell: Cell { padding: 3, value: 47 } };
    let value = store[0..1];
    value.value
}
"#;
    let mut ast = Parser::new(source).parse_module().unwrap();
    let library = include_str!("../../../core/base/iterator.vr");
    for item in Parser::new(&library).parse_module().unwrap().items {
        if matches!(&item.kind, verum_ast::ItemKind::Type(decl) if decl.name.name.as_str() == "Range")
        {
            ast.items.insert(0, item);
        }
    }
    let module =
        VbcCodegen::with_config(CodegenConfig::new("core.base.iterator").with_validation())
            .compile_module(&ast)
            .expect("custom Range index declares Cell output");
    let module = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    let entry = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|name| name.ends_with(".probe"))
        })
        .unwrap()
        .id;
    let result = Interpreter::new(Arc::new(module))
        .execute_function(entry)
        .unwrap();
    assert!(result.is_int(), "{result:?}");
    assert_eq!(result.as_i64(), 47);
}

#[test]
fn range_index_value_is_not_the_reference_returned_by_its_method() {
    let source = r#"
module core.base.iterator;
type Store is { value: Int };
implement Store {
    fn index(&self, range: Range<Int>) -> &Int { &self.value }
}
fn probe() -> Int { let store = Store { value: 47 }; store[0..1] }
"#;
    let mut ast = Parser::new(source).parse_module().unwrap();
    let library = Parser::new(include_str!("../../../core/base/iterator.vr"))
        .parse_module()
        .unwrap();
    for item in library.items {
        if matches!(&item.kind, verum_ast::ItemKind::Type(decl) if decl.name.name.as_str() == "Range")
        {
            ast.items.insert(0, item);
        }
    }
    let module = VbcCodegen::with_config(CodegenConfig::new("core.base.iterator"))
        .compile_module(&ast)
        .expect("custom range output");
    execute(module, 47);
}

#[test]
fn native_field_projection_keeps_a_borrowed_carrier() {
    execute(
        with_memory_declarations(
            r#"
type Cell is { padding: Int, value: Int };
fn read(g: &core.base.memory.Heap<Cell>) -> Int { g.value }
fn probe() -> Int {
    let g: Heap<Cell> = Heap.new(Cell { padding: 3, value: 53 });
    read(&g)
}
"#,
        )
        .expect("canonical borrowed field"),
        53,
    );
}

#[test]
fn native_carrier_aliases_preserve_index_and_field_projections() {
    execute(
        with_memory_declarations(
            r#"
type Cell is { padding: Int, value: Int };
type Owner<T> is Heap<T>;
fn read(g: &Owner<List<Owner<Cell>>>) -> Int { g[0].value }
fn probe() -> Int {
    let cell: Owner<Cell> = Heap.new(Cell { padding: 3, value: 59 });
    let g: Owner<List<Owner<Cell>>> = Heap.new([cell]);
    read(&g)
}
"#,
        )
        .expect("canonical carrier alias"),
        59,
    );
}

#[test]
fn a_mutable_slice_borrow_has_one_reference_layer() {
    value(
        r#"
fn probe() -> Int {
    let mut g: Guard<List<Int>> = Guard { marker: 99, value: [3] };
    let slice = &mut g[..];
    slice[0] = 61;
    g.value[0]
}
"#,
        61,
    );
}

#[test]
fn a_local_binding_inside_a_match_owns_its_initializer_type() {
    value(
        r#"
type Presence<T> is Absent | Present(T);
fn probe() -> Int {
    let source: Presence<Guard<List<Int>>> = Presence.Present(Guard { marker: 99, value: [67] });
    match &source {
        Presence.Present(node) => { let items = &node.value; items[0] },
        Presence.Absent => 0,
    }
}
"#,
        67,
    );
}

#[test]
fn a_generic_variant_pattern_preserves_its_array_argument_for_indexing() {
    value(
        r#"
type Choice<T> is Hit(T) | Miss;
fn middle(choice: Choice<[Int; 3]>) -> Int {
    match choice { Hit(items) => items[1], Miss => 0 }
}
fn probe() -> Int {
    let choice: Choice<[Int; 3]> = Hit([2, 27, 9]);
    middle(choice)
}
"#,
        27,
    );
}

#[test]
fn wildcard_array_parameters_keep_element_identity_without_an_extent() {
    value(
        r#"
fn element(values: [Int; _]) -> Int { values[1] }
fn probe() -> Int { element([3, 71]) }
"#,
        71,
    );
}

#[test]
fn wildcard_extent_loops_preserve_tuple_item_types_at_generic_calls() {
    let helpers = r#"
fn same<T>(first: T, second: T) -> T { first }
fn accept<Key, Value>(pairs: [(Key, Value); _], key: Key, value: Value) {
    for pair in pairs {
        same(pair.0, key);
        same(pair.1, value);
    }
}
"#;
    let valid = r#"
fn select(pairs: &[(Int, Bool); _]) -> Int {
    let mut total = 0;
    for pair in pairs {
        if same(pair.1, true) { total = total + same(pair.0, 0); }
    }
    total
}
fn probe() -> Int {
    let input = [(23, true), (99, false), (31, true)];
    select(&input)
}
"#;
    value(&format!("{helpers}\n{valid}"), 54);

    let invalid = r#"
fn bad(pairs: [(Int, Bool); _]) {
    for pair in pairs { same(pair.0, pair.1); }
}
"#;
    let error = compile(&format!("{helpers}\n{invalid}"))
        .err()
        .expect("Int and Bool cannot bind the same parameter");
    assert!(error.to_string().contains("conflicting"), "{error}");
}

#[test]
fn declared_constant_extents_are_evaluated_in_their_owner_scope() {
    value(
        r#"
const COUNT: Int = 2;
fn element(values: [Int; COUNT]) -> Int { values[1] }
fn probe() -> Int { element([3, 73]) }
"#,
        73,
    );
}

#[test]
fn an_unknown_extent_is_not_replaced_by_zero() {
    refuses("fn probe(values: [Int; MISSING]) -> Int { values[0] }");
}

#[test]
fn wildcard_and_fixed_array_metadata_remain_distinct_after_serialization() {
    use verum_vbc::types::{TypeId, TypeRef};
    let module = compile(
        r#"
fn wildcard(values: [Int; _]) {}
fn three(values: [Int; 3]) {}
fn four(values: [Int; 4]) {}
"#,
    )
    .expect("source declarations");
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    let parameter = |name| {
        module
            .functions
            .iter()
            .find(|f| module.get_string(f.name).is_some_and(|n| n.ends_with(name)))
            .unwrap()
            .semantic_parameter_types()
            .unwrap()[0]
            .clone()
            .unwrap()
    };
    let wildcard = parameter(".wildcard");
    let three = parameter(".three");
    let four = parameter(".four");
    assert_eq!(
        wildcard,
        TypeRef::Instantiated {
            base: TypeId::ARRAY,
            args: vec![TypeRef::Concrete(TypeId::INT)]
        }
    );
    assert_eq!(
        three,
        TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::INT)),
            length: 3
        }
    );
    assert_eq!(
        four,
        TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::INT)),
            length: 4
        }
    );
    assert_ne!(wildcard, three);
    assert_ne!(three, four);
    assert_eq!(
        verum_vbc::type_layout::query(
            &module,
            &wildcard,
            verum_vbc::instruction::LayoutProperty::Size
        ),
        None
    );
}

#[test]
fn packed_array_storage_does_not_grant_write_through_an_immutable_borrow() {
    refuses("fn probe(items: &[Byte; 2]) { items[0] = 1; }");
    refuses("fn probe(items: &[Byte; 2]) { let item = &mut items[0]; }");
}

#[test]
fn packed_fields_do_not_grant_write_through_an_immutable_owner() {
    refuses("type Bytes is { data: [Byte; 2] }; fn probe(items: &Bytes) { items.data[0] = 1; }");
    refuses(
        "type Bytes is { data: [Byte; 2] }; fn probe(items: &Bytes) { let item = &mut items.data[0]; }",
    );
}

#[test]
fn packed_fields_preserve_mutable_reference_permission() {
    value(
        r#"
type Bytes is { data: [Byte; 2] };
fn update(items: &mut Bytes) { items.data[0] = 79; }
fn probe() -> Int {
    let mut items = Bytes { data: [0, 0] };
    update(&mut items);
    items.data[0] as Int
}
"#,
        79,
    );
}

#[test]
fn declaration_interfaces_do_not_borrow_a_shadowed_module_extent() {
    let source = r#"
module shadow_count;
const N: Int = 2;
public fn generic<N: meta Int>(items: [Int; N]) -> Int { 0 }
public fn runtime(N: Int, items: [Int; N]) -> Int { 0 }
public fn output<N: meta Int>() -> [Int; N] { [] }
"#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("shadow_count"))
        .collect_declaration_interface(&[&ast])
        .expect("declaration interface");
    use verum_vbc::types::{TypeId, TypeRef};
    let function = |name: &str| {
        let mut matches = module.functions.iter().filter(|f| {
            module.get_string(f.name).is_some_and(|path| path.rsplit('.').next() == Some(name))
        });
        let only = matches.next().unwrap();
        assert!(matches.next().is_none());
        only
    };
    let extent = |name: &str| {
        let params = &function(name).type_params;
        assert_eq!(params.len(), 1);
        assert_eq!(module.get_string(params[0].name), Some("N"));
        TypeRef::Instantiated {
            base: TypeId::ARRAY,
            args: vec![TypeRef::Concrete(TypeId::INT), TypeRef::Generic(params[0].id)],
        }
    };
    // A meta extent is owned by the function. Runtime N has no static slot.
    assert_eq!(
        function("generic").semantic_parameter_types().unwrap()[0],
        Some(extent("generic")),
    );
    let runtime = &function("runtime").semantic_parameter_types().unwrap()[1];
    assert!(runtime.is_none(), "module N captured by runtime parameter: {runtime:?}");
    assert_eq!(function("output").semantic_return, Some(extent("output")));
}

#[test]
fn local_raw_pointer_result_reborrows_the_original_record_field() {
    value(
        r#"
implement Cell {
    fn address(&self) -> *mut Int { unsafe { &self.value as *mut Int } }
}
fn change(value: &mut Int) { *value += 3; }
fn probe() -> Int {
    let cell = Cell { padding: 40, value: 2 };
    let pointer = cell.address();
    unsafe { change(&mut *pointer); }
    cell.padding + cell.value
}
"#,
        45,
    );
}

#[test]
fn raw_reborrow_evaluates_a_pointer_producer_once() {
    value(
        r#"
implement Cell {
    fn address(&mut self) -> *mut Int {
        self.padding += 1;
        unsafe { &self.value as *mut Int }
    }
}
fn replace_value(value: &mut Int) { *value = 7; }
fn probe() -> Int {
    let mut cell = Cell { padding: 0, value: 2 };
    unsafe { replace_value(&mut *(cell.address())); }
    cell.padding * 10 + cell.value
}
"#,
        17,
    );
}

#[test]
fn projected_field_borrows_and_writes_use_the_selected_storage() {
    let body = r#"
type Mark is { count: Int };
implement Mark { fn increment(&mut self) { self.count += 1; } }
type Pocket is { cells: List<Int>, offset: Int, mark: Mark };
type Switch is { read_side: Pocket, write_side: Pocket };
implement Deref for Switch {
    type Target = Pocket;
    fn deref(&self) -> &Pocket { &self.read_side }
}
implement DerefMut for Switch {
    fn deref_mut(&mut self) -> &mut Pocket { &mut self.write_side }
}
fn advance(value: &mut Int) { *value = *value + 1; }
fn probe() -> Int {
    let mut gate = Switch {
        read_side: Pocket { cells: [11], offset: 13, mark: Mark { count: 5 } },
        write_side: Pocket { cells: [17], offset: 19, mark: Mark { count: 7 } },
    };
    let original = &gate.offset;
    let before = *original;
    advance(&mut gate.offset);
    gate.offset += 3;
    gate.cells[0] = 37;
    gate.offset = gate.write_side.offset + 2;
    gate.mark.increment();
    before + gate.read_side.cells[0] + gate.write_side.cells[0] + gate.write_side.offset
        + gate.write_side.mark.count + gate.read_side.mark.count
}
"#;
    value(body, 99);
    // Both forms must select the writable side for every mutation, including
    // a method called on a nested field. The initial borrow reads the other side.
    let explicit = body
        .replace("gate.offset", "(*gate).offset")
        .replace("gate.cells", "(*gate).cells")
        .replace("gate.mark", "(*gate).mark");
    value(&explicit, 99);
}

#[test]
fn explicit_projection_does_not_upgrade_a_shared_or_read_only_place() {
    for body in [
        "fn probe(g: Guard<Cell>) { (*g).value = 1; }",
        "fn probe(g: &Guard<Cell>) { (**g).value = 1; }",
        "fn probe(g: &Guard<Cell>) { let field = &mut (**g).value; }",
        r#"
type ReadOnly is { cell: Cell };
implement Deref for ReadOnly { type Target = Cell; fn deref(&self) -> &Cell { &self.cell } }
fn probe() {
    let mut g = ReadOnly { cell: Cell { padding: 3, value: 7 } };
    (*g).value = 1;
}
"#,
    ] {
        let error = compile(body).err().unwrap_or_else(|| panic!("unexpected write access: {body}"));
        assert!(error.to_string().contains("mutable"), "{body}: {error}");
    }
}

#[test]
fn mutable_outer_reference_cannot_upgrade_a_shared_record_field() {
    for body in [
        "fn probe(g: &mut Shared<Cell>) { g.count = 1; }",
        "fn probe(g: &mut Shared<Cell>) { g.count += 1; }",
        "fn probe(g: &mut Shared<Cell>) -> &mut Int { &mut g.count }",
        "fn probe(g: &mut Shared<Cell>) { g.items[0] = 1; }",
        "fn probe(g: &mut Shared<Cell>) { g.inner.count = 1; }",
        "fn probe(g: &mut Shared<Cell>) { g.inner.increment(); }",
    ] {
        let source = format!(
            "type Inner is {{ count: Int }}; implement Inner {{ fn increment(&mut self) {{ self.count += 1; }} }} type Cell is {{ count: Int, items: List<Int>, inner: Inner }}; {body}"
        );
        let refusal = with_memory_declarations(&source).err().expect(body).to_string();
        assert!(
            refusal.contains("mutable") && (refusal.contains("field") || refusal.contains("index")),
            "{body}: {refusal}"
        );
    }
}

#[test]
fn a_same_named_method_does_not_declare_a_field_projection() {
    let result = compile(r#"
type Lens is { target: Cell };
implement Lens { fn deref(&self) -> &Cell { &self.target } }
fn probe(lens: Lens) -> &Int { &lens.padding }
"#);
    let refusal = result.err().expect("the record has no Deref implementation");
    assert!(refusal.to_string().contains("field `padding`"), "{refusal}");
}

#[test]
fn t5640_compound_assignment_through_deref_mut_guard_updates_inner_and_preserves_guard() {
    // Regression test for T5640: `*capacity += n` and `*capacity -= 1` in
    // `Semaphore.add_permits` / `Semaphore.forget_permit` must dispatch through
    // `DerefMut::deref_mut` rather than reading/overwriting the guard's own
    // ObjectHeader word 0 (which corrupted MutexGuard's TypeId on DropTyped).
    let body = r#"
type CounterGuard is { sentinel: Int, target: Int };
implement Deref for CounterGuard {
    type Target = Int;
    fn deref(&self) -> &Int { &self.target }
}
implement DerefMut for CounterGuard {
    fn deref_mut(&mut self) -> &mut Int { &mut self.target }
}
fn probe() -> Int {
    let mut guard = CounterGuard { sentinel: 1000, target: 3 };
    *guard += 7;
    *guard -= 2;
    guard.sentinel + *guard
}
"#;
    value(body, 1008);

    // Negative control: compound assignment through an immutable or read-only
    // Deref-only guard must be rejected rather than silently mutating.
    for bad in [
        r#"
type CounterGuard is { target: Int };
implement Deref for CounterGuard { type Target = Int; fn deref(&self) -> &Int { &self.target } }
implement DerefMut for CounterGuard { fn deref_mut(&mut self) -> &mut Int { &mut self.target } }
fn probe() {
    let guard = CounterGuard { target: 3 };
    *guard += 7;
}
"#,
        r#"
type ReadOnlyGuard is { target: Int };
implement Deref for ReadOnlyGuard { type Target = Int; fn deref(&self) -> &Int { &self.target } }
fn probe() {
    let mut guard = ReadOnlyGuard { target: 3 };
    *guard += 7;
}
"#,
    ] {
        let error = compile(bad).err().unwrap_or_else(|| panic!("expected mutable DerefMut rejection: {bad}"));
        assert!(error.to_string().contains("mutable"), "{bad}: {error}");
    }
}

#[test]
fn t5629_exclusive_mut_ref_guard_grants_exclusive_list_element_borrow() {
    // Regression test for T5629: a MutexGuard-shaped wrapper holding `&LockCell<T>`
    // uses `@intrinsic("exclusive_mut_ref", &self.cell.data)` in `deref_mut` so
    // passing `&mut (*guard).items` into a helper that takes `&mut xs[i]` carries
    // READ | WRITE | EXCLUSIVE (0x13) instead of failing CapabilityDenied (0x13 vs 0x3).
    let body = r#"
type Bucket is { items: List<Int> };
type LockCell<T> is { data: T };
type LockGuard<T> is { cell: &LockCell<T> };
implement<T> Deref for LockGuard<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.cell.data }
}
implement<T> DerefMut for LockGuard<T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { @intrinsic("exclusive_mut_ref", &self.cell.data) }
    }
}
fn bump_elem(xs: &mut List<Int>, idx: Int, delta: Int) {
    let slot = &mut xs[idx];
    *slot = *slot + delta;
}
fn probe() -> Int {
    let cell = LockCell { data: Bucket { items: [10, 20, 30] } };
    let mut guard = LockGuard { cell: &cell };
    bump_elem(&mut (*guard).items, 1, 22);
    (*guard).items[1]
}
"#;
    value(body, 42);
}
