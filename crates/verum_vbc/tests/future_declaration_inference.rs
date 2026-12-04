#![cfg(feature = "codegen")]
//! Await combines constructor and contextual declarations without confusing
//! owner binders with the enclosing callable's generic parameter IDs.
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    module::VbcModule,
    serialize::serialize_module,
};

const ENV: &str = r#"
type Poll<T> is Ready(T) | Pending;
type Waker is { marker: Int };
type Context is { waker: &Waker };
implement Context {
    fn from_waker(waker: &Waker) -> Context { Context { waker: waker } }
}
fn noop_waker() -> Waker { Waker { marker: 0 } }
type Thread is ();
implement Thread { fn yield_now() {} }
type Future is protocol {
    type Output;
    fn poll(&mut self, cx: &mut Context) -> Poll<Self.Output>;
};
public type Maybe<T> is None | Some(T);
type Tagged<P, T> is { value: T };
implement<P, T> Future for Tagged<P, T> {
    type Output = Maybe<P>;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Maybe<P>> {
        let value = self.value;
        let f = || value;
        f();
        Poll.Ready(Maybe.None)
    }
}
public type Ready<T> is { value: T };
implement<T> Future for Ready<T> {
    type Output = T;
    fn poll(&mut self, _cx: &mut Context) -> Poll<T> { Poll.Ready(self.value) }
}
"#;

fn compile(body: &str, bootstrap: bool) -> Result<VbcModule, String> {
    compile_in("future_declarations", body, bootstrap)
}

fn compile_in(owner: &str, body: &str, bootstrap: bool) -> Result<VbcModule, String> {
    let source = format!("module {owner};\n{ENV}\n{body}");
    let ast = Parser::new(&source).parse_module().expect("source grammar");
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new(owner));
    if bootstrap {
        compiler
            .collect_unit_declarations(&[&ast])
            .map_err(|error| error.to_string())?;
        compiler
            .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
            .map_err(|error| error.to_string())?;
        compiler
            .finalize_module_from_state()
            .map_err(|error| error.to_string())
    } else {
        compiler
            .compile_module(&ast)
            .map_err(|error| error.to_string())
    }
}

fn run(body: &str, expected: i64) {
    run_in("future_declarations", body, expected);
}

fn run_in(owner: &str, body: &str, expected: i64) {
    for bootstrap in [false, true] {
        let module = compile_in(owner, body, bootstrap)
            .unwrap_or_else(|error| panic!("bootstrap={bootstrap}: {error}"));
        let decoded = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for (route, module) in [("source", module), ("serialized", decoded)] {
            let entry = module.find_function_by_name(&format!("{owner}.probe")).unwrap();
            let result = Interpreter::new(Arc::new(module))
                .execute_function(entry)
                .unwrap_or_else(|error| panic!("{route} bootstrap={bootstrap}: {error}"));
            assert!(result.is_int(), "{route} bootstrap={bootstrap}: {result:?}");
            assert_eq!(result.as_i64(), expected, "{route} bootstrap={bootstrap}");
        }
    }
}

#[test]
fn inherited_callback_uses_its_declaring_protocols_member() {
    let source = r#"
type Source is protocol { type Item; fn read(&self) -> Self.Item; };
type Transform is protocol extends Source {
    fn apply_value<T, F: fn(Self.Item) -> T>(self, callback: F) -> T {
        callback(self.read())
    }
};
type Caption is protocol { type Item; };
type Meter is { value: Int };
implement Source for Meter {
    type Item = Int;
    fn read(&self) -> Int { self.value }
}
implement Caption for Meter { type Item = Text; }
implement<S: Source> Transform for S {}
fn add(value: Int) -> Int { value + 32 }
fn probe() -> Int {
    let meter = Meter { value: 41 };
    meter.apply_value<Int, fn(Int) -> Int>(add)
}
"#;
    run(source, 73);
    for bootstrap in [false, true] {
        let wrong_input = source.replace("fn add(value: Int) -> Int { value + 32 }",
            "fn add(value: Text) -> Int { 73 }").replace("apply_value<Int, fn(Int)", "apply_value<Int, fn(Text)");
        assert!(compile(&wrong_input, bootstrap).is_err());
        let wrong_result = source.replace("apply_value<Int, fn(Int)", "apply_value<Text, fn(Int)");
        assert!(compile(&wrong_result, bootstrap).is_err());
    }
}

#[test]
fn await_and_select_poll_the_future_bound_of_the_actual_operand() {
    run_in("core.async.future", r#"
type Count is { wait: Int, result: Int };
implement Future for Count {
    type Output = Int;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> {
        if self.wait > 0 {
            self.wait = self.wait - 1;
            Poll.Pending
        } else { Poll.Ready(self.result) }
    }
}
async fn finish<F: Future>(job: F) -> F.Output { job.await }
async fn relay<G: Future>(job: G) -> G.Output { finish(job) }
async fn pick<A: Future<Output = Int>, B: Future<Output = Int>>(left: A, right: B) -> Int {
    select biased { a = left.await => a, b = right.await => b }
}
async fn probe() -> Int {
    relay(Count { wait: 2, result: 41 }) +
        pick(Count { wait: 2, result: 101 }, Count { wait: 0, result: 32 })
}
"#, 73);
}

#[test]
fn an_unrelated_poll_method_does_not_make_an_await_operand_a_future() {
    run_in("core.async.future", r#"
type Readout is protocol { fn poll(&mut self, cx: &mut Context) -> Poll<Int>; };
type Meter is { reading: Int };
implement Readout for Meter {
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> { panic("not a Future"); }
}
async fn carry<T: Readout>(value: T) -> T { value.await }
async fn probe() -> Int { carry(Meter { reading: 73 }).reading }
"#, 73);
}

fn refuse(body: &str, message: &str) {
    for bootstrap in [false, true] {
        let error = compile(body, bootstrap)
            .expect_err("missing/conflicting declaration must refuse compilation");
        assert!(error.contains(message), "bootstrap={bootstrap}: {error}");
    }
}

#[test]
fn awaited_calls_preserve_the_selected_payload_for_methods_and_owned_parameters() {
    run(
        r#"
type Packet<T> is { value: T };
implement<T> Packet<T> {
    fn take(self) -> T { self.value }
}
async fn packet<T>(value: T) -> Packet<T> { Packet { value: value } }
fn unpack<T>(packet: Packet<T>) -> T { packet.value }
async fn delayed(value: Int) -> Ready<Int> { Ready { value: value } }
fn ready_value(value: Int) -> Ready<Int> { Ready { value: value } }
async fn probe() -> Int {
    let nested = delayed(7).await;
    packet(23).await.take() + unpack(packet(4).await) + nested.await + ready_value(3).await
}
        "#,
        37,
    );
}

#[test]
fn an_awaited_call_cannot_claim_an_incompatible_return_type() {
    refuse(
        r#"
async fn number() -> Int { 37 }
async fn wrong() -> Bool { number().await }
fn probe() -> Int { 0 }
        "#,
        "awaited call output conflicts with its contextual declaration",
    );
}

#[test]
fn contextual_output_and_field_values_use_distinct_owner_and_caller_binders() {
    run(
        r#"
async fn choose<X, P, T>(x: X, value: T) -> Maybe<P> {
    Tagged { value: value }.await
}

async fn probe() -> Int {
    match choose<Int, Bool, Int>(0, 7).await { Maybe.None => 37, Maybe.Some(_) => 0 }
}
"#,
        37,
    );
}

#[test]
fn method_shadow_binders_remain_distinct_from_the_generic_receiver() {
    run(
        r#"
type Factory<P> is { marker: P };
implement<P> Factory<P> {
    async fn choose<P, T>(&self, value: T) -> Maybe<P> { Tagged { value: value }.await }
}
async fn probe() -> Int {
    let factory: Factory<Int> = Factory { marker: 0 };
    match factory.choose<Bool, Int>(7).await { Maybe.None => 37, Maybe.Some(_) => 0 }
}
"#,
        37,
    );
}

#[test]
fn parenthesized_annotated_initializer_supplies_only_its_own_output_context() {
    run(
        r#"
async fn probe() -> Int {
    let result: Maybe<Bool> = (((Tagged { value: 7 }.await)));
    match result { Maybe.None => 37, Maybe.Some(_) => 0 }
}
"#,
        37,
    );
}

#[test]
fn annotated_output_conflicting_with_the_constructed_future_is_rejected() {
    refuse(
        r#"
async fn probe() -> Int {
    let value: Bool = (Ready { value: 7 }.await);
    if value { 37 } else { 0 }
}
"#,
        "Future.Output conflicts with its contextual declaration",
    );
}

#[test]
fn discarded_phantom_future_cannot_take_evidence_from_enclosing_return_type() {
    refuse(
        r#"
async fn probe() -> Int {
    Tagged { value: 7 }.await;
    37
}
"#,
        "has no complete ownership declaration",
    );
}

#[test]
fn nested_await_does_not_consume_a_binary_initializers_bool_annotation() {
    run(
        r#"
async fn probe() -> Int {
    let equal: Bool = (Ready { value: 7 }.await) == 7;
    if equal { 37 } else { 0 }
}
"#,
        37,
    );
}

#[test]
fn renamed_reordered_impl_parameters_normalize_associated_output_to_owner_scope() {
    let body = r#"
type Pair<X, Y> is { left: X, right: Y };
implement<A, B> Future for Pair<B, A> {
    type Output = A;
    fn poll(&mut self, _cx: &mut Context) -> Poll<A> { Poll.Ready(self.right) }
}
async fn probe() -> Int {
    let ready: Bool = Pair { left: 5, right: true }.await;
    if ready { 37 } else { 0 }
}
"#;
    for bootstrap in [false, true] {
        let module = compile(body, bootstrap)
            .unwrap_or_else(|error| panic!("bootstrap={bootstrap}: {error}"));
        let module = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        let pair = module
            .types
            .iter()
            .find(|ty| {
                module
                    .get_string(ty.name)
                    .is_some_and(|name| name == "Pair" || name == "future_declarations.Pair")
            })
            .unwrap();
        let output = pair
            .protocols
            .iter()
            .flat_map(|protocol| &protocol.associated_types)
            .find(|(name, _)| module.get_string(*name) == Some("Output"))
            .unwrap();
        assert_eq!(
            output.1,
            verum_vbc::types::TypeRef::Generic(pair.type_params[1].id),
            "Output=A must refer to the owner's second argument, not an impl-local ID"
        );
        let entry = module
            .find_function_by_name("future_declarations.probe")
            .unwrap();
        let result = Interpreter::new(Arc::new(module))
            .execute_function(entry)
            .unwrap_or_else(|error| panic!("bootstrap={bootstrap}: {error}"));
        assert!(result.is_int(), "bootstrap={bootstrap}: {result:?}");
        assert_eq!(result.as_i64(), 37, "bootstrap={bootstrap}");
    }
}

#[test]
fn lifetime_only_future_keeps_borrowed_fields_and_composite_output_declaration() {
    run(
        r#"
type Result<T, E> is Ok(T) | Err(E);
type Borrowed<'a> is { value: &'a mut Int };
implement<'a> Future for Borrowed<'a> {
    type Output = Result<Int, Bool>;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Result<Int, Bool>> {
        *self.value = *self.value + 1;
        Poll.Ready(Result.Ok(*self.value))
    }
}
async fn read<'a>(value: &'a mut Int) -> Result<Int, Bool> { Borrowed { value: value }.await }
async fn probe() -> Int {
    let mut value = 36;
    match read(&mut value).await {
        Result.Ok(answer) => { assert(value == 37); answer },
        Result.Err(_) => 0,
    }
}
"#,
        37,
    );
}

#[test]
fn unannotated_local_constructor_preserves_its_complete_future_declaration() {
    run(
        r#"
async fn probe() -> Int {
    let ready = Ready { value: 7 };
    ready.await
}
"#,
        7,
    );
}

#[test]
fn contextual_field_instantiates_a_declared_static_constructor() {
    run(
        r#"
type Cell<T> is { stored: Maybe<T> };
implement<T> Cell<T> {
    fn empty() -> Cell<T> { Cell { stored: Maybe.None } }
}
type Held<T> is { cell: Cell<T> };
implement<T> Future for Held<T> {
    type Output = Maybe<T>;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Maybe<T>> { Poll.Ready(Maybe.None) }
}
async fn probe() -> Int {
    let value: Maybe<Bool> = Held { cell: Cell.empty() }.await;
    match value { Maybe.None => 37, Maybe.Some(_) => 0 }
}
"#,
        37,
    );
}

#[test]
fn future_output_resolves_nested_associated_members_of_its_declared_receiver() {
    run(r#"
type Stream is protocol { type Item; };
type AsyncIterator is protocol { type Item; };
type Source<T> is { value: T };
implement<T> Stream for Source<T> { type Item = T; }
implement<T> AsyncIterator for Source<T> { type Item = T; }
type Next<S: Stream> is { source: &mut S };
implement<S: Stream> Future for Next<S> {
    type Output = Maybe<S.Item>;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Maybe<S.Item>> { Poll.Ready(Maybe.None) }
}
async fn probe() -> Int {
    let mut source = Source { value: 7 };
    let result: Maybe<Int> = Next { source: &mut source }.await;
    match result { Maybe.None => 37, Maybe.Some(_) => 0 }
}
"#, 37);
}

#[test]
fn generic_await_resolves_nested_output_from_the_callers_member_equation() {
    run(r#"
type Stream is protocol { type Item; };
type Input is { value: Int };
implement Stream for Input { type Item = Int; }
type Next<S: Stream> is { source: S };
implement<S: Stream> Future for Next<S> {
    type Output = Maybe<S.Item>;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Maybe<S.Item>> { Poll.Ready(Maybe.None) }
}
async fn read<A, S: Stream<Item = A>>(source: S) -> Maybe<A> {
    Next { source: source }.await
}
async fn probe() -> Int {
    match read<Int, Input>(Input { value: 5 }).await { Maybe.None => 37, Maybe.Some(_) => 0 }
}
"#, 37);
}

#[test]
fn a_same_named_member_on_another_generic_bound_cannot_supply_the_output() {
    refuse(r#"
type Stream is protocol { type Item; };
type Other is protocol { type Item; };
type Next<S: Stream> is { source: S };
implement<S: Stream> Future for Next<S> {
    type Output = Maybe<S.Item>;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Maybe<S.Item>> { Poll.Ready(Maybe.None) }
}
async fn read<A, S: Other<Item = A>>(source: S) -> Maybe<A> {
    Next { source: source }.await
}
"#, "Future.Output has no ownership declaration");
}

#[test]
fn conflicting_associated_members_cannot_authorize_future_output() {
    refuse(r#"
type Stream is protocol { type Item; };
type Other is protocol { type Item; };
type Source<T> is { value: T };
implement<T> Stream for Source<T> { type Item = T; }
implement<T> Other for Source<T> { type Item = Bool; }
type Next<S: Stream> is { source: &mut S };
implement<S: Stream> Future for Next<S> {
    type Output = Maybe<S.Item>;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Maybe<S.Item>> { Poll.Ready(Maybe.None) }
}
async fn probe() -> Int {
    let mut source = Source { value: 7 };
    let result: Maybe<Int> = Next { source: &mut source }.await;
    37
}
"#, "Future.Output has no ownership declaration");
}

#[test]
fn imported_future_uses_the_qualified_factory_and_poll_declarations() {
    let source = Parser::new(&format!("module core.jobs;\n{ENV}\npublic type Token is {{ code: Int }}; public fn empty<T>() -> (Int, Ready<Maybe<T>>) {{ (0, Ready {{ value: Maybe.None }}) }} public fn create<T>(v: T) -> Ready<T> {{ Ready {{ value: v }} }}")).parse_module().unwrap();
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("core.jobs"));
    let library = producer.compile_module(&source).unwrap();
    let probe = Parser::new("module app; type Token is { flag: Bool }; async fn probe() -> Int { let (_, rx) = core.jobs.empty<core.jobs.Token>(); let value: core.jobs.Maybe<core.jobs.Token> = rx.await; core.jobs.create(37).await }")
        .parse_module()
        .unwrap();
    // Use the same relocation pass as an archive-backed compilation before
    // running the consumer, so a pool-local callee ID cannot pass by accident.
    let mut merged = VbcCodegen::with_config(CodegenConfig::new("app"));
    merged.import_functions(&producer.export_functions());
    merged
        .import_bootstrap_nominal_dependencies(&[&probe], &[&library])
        .unwrap();
    // All bodies are selected below, including private closures outside the
    // consumer's source dependency set. Match the archive loader's type import.
    merged.import_archive_module_types(&library);
    let ids = library.functions.iter().map(|f| (f.id.0, f.id)).collect();
    merged.merge_archive_function_bodies(&library, &ids);
    merged.collect_unit_declarations(&[&probe]).unwrap();
    merged
        .compile_unit_items(&[&probe], ItemFailurePolicy::Strict)
        .unwrap();
    let linked = merged.finalize_module_from_state().unwrap();
    let entry = linked.find_function_by_name("app.probe").unwrap();
    assert_eq!(
        Interpreter::new(Arc::new(linked))
            .execute_function(entry)
            .unwrap()
            .as_i64(),
        37
    );
}

#[test]
fn typed_tuple_factory_preserves_the_declared_future_on_destructuring() {
    run(
        r#"
fn channel<T>(value: T) -> (Int, Ready<T>) { (0, Ready { value: value }) }
async fn result<A>(x: A) -> A {
    let (sender, receiver) = channel<A>(x);
    receiver.await
}
async fn probe() -> Int {
    let (sender, receiver) = channel<Int>(37);
    if result<Bool>(true).await { receiver.await } else { 0 }
}
"#,
        37,
    );
}

#[test]
fn inferred_factory_result_retains_reordered_owner_arguments() {
    run(
        r#"
type Index is protocol { fn index() -> Int; };
type Left is { marker: Int };
type Right is { marker: Int };
implement Index for Left { fn index() -> Int { 3 } }
implement Index for Right { fn index() -> Int { 7 } }
type Pair<A, B> is { marker: Int };
implement<A: Index, B: Index> Pair<A, B> {
    fn code(&self) -> Int { A.index() * 10 + B.index() }
}
fn factory<X, Y, Z>() -> Pair<Y, X> { Pair { marker: 0 } }
fn forwarded<L: Index, R: Index>() -> Int {
    let pair = factory<L, R, Bool>();
    pair.code()
}
fn probe() -> Int {
    let pair = factory<Left, Right, Bool>();
    pair.code() * 100 + forwarded<Right, Left>()
}
"#,
        7337,
    );
}

#[test]
fn projected_generic_fields_forward_their_callers_binders() {
    run(
        r#"
type Index is protocol { fn index() -> Int; };
type Left is { marker: Int };
type Right is { marker: Int };
implement Index for Left { fn index() -> Int { 3 } }
implement Index for Right { fn index() -> Int { 7 } }
type Vector<A, B> is { marker: Int };
type Carrier<P, Q> is { value: Vector<Q, P> };
fn encode<X: Index, Y: Index>(v: Vector<X, Y>) -> Int { X.index() * 10 + Y.index() }
fn project<P: Index, Q: Index>(c: Carrier<P, Q>) -> Int { encode(c.value) }
fn probe() -> Int {
    let v: Vector<Right, Left> = Vector { marker: 0 };
    let c: Carrier<Left, Right> = Carrier { value: v };
    project(c)
}
"#,
        73,
    );
}

#[test]
fn incompatible_future_output_declarations_cannot_authorize_a_poll() {
    refuse(
        r#"
type Ambiguous is { marker: Int };
implement Future for Ambiguous {
    type Output = Int;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> { Poll.Ready(self.marker) }
}
implement Future for Ambiguous {
    type Output = Bool;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Bool> { Poll.Ready(true) }
}
async fn probe() -> Int { let pending = Ambiguous { marker: 9 }; pending.await }
"#,
        "conflicting or unproved source definition for future_declarations.Ambiguous.poll",
    );
}
