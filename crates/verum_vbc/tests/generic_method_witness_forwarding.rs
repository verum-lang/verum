//! Generic method calls forward the caller's declaration-owned parameter IDs.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;
#[path = "fixtures/protocol_v274.rs"]
mod protocol_v274;

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, CodegenErrorKind, CodegenResult, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
};

const TYPES: &str = r#"
mount core.base.protocols.Drop;
type Count is { value: Int };
type affine Ticket is { count: &mut Count };
implement Drop for Ticket { fn drop(&mut self) { self.count.value = self.count.value + 1; } }
type Sink<T> is { marker: Int };
implement<T> Sink<T> {
    fn consume(&self, value: T) { let owned: T = value; drop(owned); }
}
"#;

#[test]
fn callback_projection_keeps_the_receiver_binder_across_method_substitution() {
    let source = r#"
        type Source is protocol {
            type Item;
            fn item(&self) -> Self.Item;
            fn apply<B, F: fn(B, Self.Item) -> B>(&self, initial: B, step: F) -> B {
                step(initial, self.item())
            }
        };
        type Meter is { value: Int };
        implement Source for Meter {
            type Item = Int;
            fn item(&self) -> Int { self.value }
        }
        fn add(acc: Int, item: Int) -> Int { acc + item }
        fn aggregate<I: Source, B, F: fn(B, I.Item) -> B>(input: &I, initial: B, step: F) -> B {
            input.apply(initial, step)
        }
        fn probe() -> Int { aggregate(&Meter { value: 3 }, 70, add) }
    "#;
    for bootstrap in [false, true] {
        let parsed = Parser::new(source).parse_module().unwrap();
        let module = lower(&parsed, bootstrap).unwrap();
        let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        for module in [module, wire] {
            let entry = module.find_function_by_name("forwarding.probe").unwrap();
            let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
        }

        // A callback accepting the accumulator twice cannot promise to accept
        // the selected item of every source. The concrete call uses Int for
        // both, so judging only that instantiation would miss the error.
        let wrong = source.replace("fn(B, I.Item) -> B", "fn(B, B) -> B");
        let parsed = Parser::new(&wrong).parse_module().unwrap();
        let error = lower(&parsed, bootstrap).unwrap_err();
        assert!(error.to_string().contains("method arguments do not establish"), "{error}");
    }
}

#[test]
fn protocol_instance_methods_bind_the_receivers_and_methods_own_arguments() {
    let source = r#"
        type Label is protocol { fn number(&self) -> Int; };
        type Mark is { value: Int };
        implement Label for Mark { fn number(&self) -> Int { self.value } }
        type Blank is {};
        type Reader<P> is protocol {
            async fn read<T: Label>(&self, left: &T, right: &T, prior: &P) -> Int;
        };
        type Store<K> is { marker: K };
        implement<K> Reader<K> for Store<K> {
            async fn read<U: Label>(&self, left: &U, right: &U, prior: &K) -> Int {
                if U.id == Mark.id && K.id == Bool.id { left.number() + right.number() } else { -1 }
            }
        }
        async fn forward<H: Reader<Bool>>(reader: &H) -> Int {
            let mark = Mark { value: 9 };
            reader.read(&mark, &mark, &true).await + reader.read<Mark>(&mark, &mark, &true).await
        }
        async fn probe() -> Int { let store = Store { marker: true }; forward(&store).await }
    "#;
    for bootstrap in [false, true] {
        let ast = Parser::new(source).parse_module().unwrap();
        let module = lower(&ast, bootstrap).unwrap();
        let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        let legacy = protocol_v274::with_legacy_rows(wire.clone(), &["Store", "Mark"]);
        for module in [module, wire, legacy] {
            let entry = module.find_function_by_name("forwarding.probe").unwrap();
            let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(36));
        }
        for (invalid, diagnostic) in [
            (source.replace("read(&mark, &mark", "read(&mark, &true"), "operand does not establish its declared type"),
            (source.replace("Mark { value: 9 }", "Blank {}").replace("read<Mark>", "read<Blank>"),
             "method arguments do not establish the declared protocol requirements"),
        ] {
            let ast = Parser::new(&invalid).parse_module().unwrap();
            let error = lower(&ast, bootstrap).unwrap_err().to_string();
            assert!(error.contains(diagnostic), "{error}");
        }
    }
}

#[test]
fn a_generic_method_of_a_nullary_protocol_requires_its_implementations_scope() {
    let ast = Parser::new(r#"
        type Port is protocol { fn send<T>(&self, packet: &T) -> Int; };
        type Distractor is protocol { fn send<T>(&self, packet: &T) -> Int; };
        type Server is {};
        implement Distractor for Server { fn send<T>(&self, packet: &T) -> Int { 0 } }
        implement Port for Server {
            fn send<T>(&self, packet: &T) -> Int { if T.id == Int.id { 73 } else { 0 } }
        }
        fn forward<H: Port>(handler: &H) -> Int { handler.send(&13) }
        fn probe() -> Int { let server = Server {}; forward(&server) }
    "#).parse_module().unwrap();
    for bootstrap in [false, true] {
        let source = lower(&ast, bootstrap).unwrap();
        let bytes = serialize_module(&source).unwrap();
        let wire = deserialize_module(&bytes).unwrap();
        let entry = source.find_function_by_name("forwarding.probe").unwrap();
        let find_type = |name| source.types.iter()
            .find(|ty| source.get_string(ty.name) == Some(name)).unwrap().id;
        let (server, port, distractor) = (find_type("Server"), find_type("Port"), find_type("Distractor"));
        let legacy = protocol_v274::with_legacy_rows(wire.clone(), &["Server"]);
        for module in [source.clone(), wire] {
            let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
        }
        let mut tampered = source.clone();
        let owner = tampered.types.iter_mut().find(|ty| ty.id == server).unwrap();
        let foreign = owner.protocols.iter().find(|row| row.protocol.0 == distractor.0).unwrap().methods[0];
        let row = owner.protocols.iter_mut().find(|row| row.protocol.0 == port.0).unwrap();
        assert!(row.application.as_ref().unwrap().arguments.is_empty());
        row.methods[0] = foreign;
        let mut vm = Interpreter::try_new_validated(tampered.into()).unwrap();
        assert!(vm.execute_function(entry).unwrap_err().to_string().contains("no implementation"));

        let mut vm = Interpreter::try_new_validated(legacy.into()).unwrap();
        assert!(vm.execute_function(entry).unwrap_err().to_string().contains("no implementation"));
    }
}

#[test]
fn specialized_instance_edges_require_an_adjacent_witness_and_one_exact_source_declaration() {
    use verum_vbc::{
        Instruction, Reg, RegRange,
        mono::{InstantiationGraph, discover_call_instantiations},
        types::{TypeId, TypeRef},
    };
    let ast = Parser::new(TYPES).parse_module().unwrap();
    let original = lower(&ast, true).unwrap();
    let mut module = deserialize_module(&serialize_module(&original).unwrap()).unwrap();
    let id = module.find_function_by_name("forwarding.Sink.consume").unwrap();
    let declaration = module.get_function(id).unwrap().clone();
    let actual = [TypeRef::Concrete(TypeId::INT)];
    let witness = Instruction::SetCallWitness { type_args: actual.to_vec() };
    let call = |name, count| Instruction::CallM {
        dst: Reg(2), receiver: Reg(0), method_id: name,
        args: RegRange { start: Reg(1), count },
    };
    let mut graph = InstantiationGraph::new();
    let qualified = declaration.name.0;
    let suffix = module.intern_string("Sink.consume").0;
    for instructions in [
        vec![witness.clone(), call(suffix, 1)],
        vec![witness.clone(), call(qualified, 0)],
        vec![witness.clone(), Instruction::Nop, call(qualified, 1)],
    ] {
        discover_call_instantiations(&module, &instructions, 0, &mut graph).unwrap();
        assert!(graph.is_empty());
    }
    let instructions = [witness, call(qualified, 1)];
    discover_call_instantiations(&module, &instructions, 0, &mut graph).unwrap();
    assert!(graph.contains(id, &actual));
    module.add_function(declaration);
    let mut ambiguous = InstantiationGraph::new();
    let error = discover_call_instantiations(&module, &instructions, 0, &mut ambiguous).unwrap_err();
    assert!(error.to_string().contains("competing instance declarations"));
    assert!(ambiguous.is_empty());
}

fn lower(ast: &verum_ast::Module, bootstrap: bool) -> CodegenResult<verum_vbc::module::VbcModule> {
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("forwarding"));
    canonical_drop::initialize(&mut codegen);
    if bootstrap {
        codegen.collect_unit_declarations(&[ast])?;
        codegen.compile_unit_items(&[ast], ItemFailurePolicy::Strict)?;
        codegen.finalize_module_from_state()
    } else {
        codegen.compile_additional_module(ast)
    }
}

fn run(source: &str) {
    let ast = Parser::new(&format!("{TYPES}\n{source}")).parse_module().unwrap();
    for bootstrap in [false, true] {
        let mut module = lower(&ast, bootstrap).unwrap();
        // The VBC handoff must work independently of optional analysis metadata.
        for function in &mut module.functions {
            function.value_uses = None;
        }
        let module = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        let entry = module.find_function_by_name("forwarding.probe").unwrap();
        let result = Interpreter::new(Arc::new(module)).execute_function(entry);
        assert_eq!(
            result.unwrap().as_i64(), 1,
            "bootstrap={bootstrap}: exactly one resource owner"
        );
    }
}

#[test]
fn static_factories_retain_the_implementation_receiver_across_binder_reordering() {
    let source = r#"
        type Pair<A, B> is { marker: Int };
        implement<A, B> Pair<A, B> {
            fn fresh() -> Pair<A, B> { Pair { marker: 0 } }
            fn from_values(left: A, right: B) -> Pair<A, B> { Pair { marker: 1 } }
            fn left(&self) -> UInt64 { A.id }
            fn right(&self) -> UInt64 { B.id }
        }
        implement<Y, X> Pair<X, Y> {
            fn check<Extra>(&self, extra: Extra) -> Bool {
                let a = Self.fresh();
                let b = Pair.fresh();
                let reversed = Pair.from_values(true, 37);
                a.left() == X.id && a.right() == Y.id && b.left() == X.id && b.right() == Y.id
                    && reversed.left() == Bool.id && reversed.right() == Int.id
            }
        }
        fn probe() -> Int {
            let p: Pair<Int, Bool> = Pair { marker: 0 };
            if p.check<Text>("third") { 1 } else { 0 }
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    for bootstrap in [false, true] {
        let module = lower(&ast, bootstrap).unwrap();
        let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        for module in [module, wire] {
            let entry = module.find_function_by_name("forwarding.probe").unwrap();
            let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(1));
        }
        let conflicting = source.replace("Pair.from_values(true, 37)", "Self.from_values(true, 37)");
        let invalid = Parser::new(&conflicting).parse_module().unwrap();
        assert!(lower(&invalid, bootstrap).is_err(), "Self must keep its selected parameters");
    }
}

#[test]
fn a_dispatched_source_method_receives_its_owned_parameter() {
    run(r#"
type Map<K, V> is { marker: Int };
implement<K, V> Map<K, V> {
    fn consume(&self, value: V) {}
    fn forward(&self, value: V) { self.consume(value); }
}
fn probe() -> Int {
    let mut count = Count { value: 0 };
    let table: Map<Int, Ticket> = Map { marker: 0 };
    table.forward(Ticket { count: &mut count });
    count.value
}
"#);
}

#[test]
fn a_generic_function_forwards_its_witness_to_a_borrowed_receiver() {
    run(r#"
fn forward<T>(sink: &Sink<T>, value: T) { sink.consume(value); }
fn probe() -> Int {
    let mut count = Count { value: 0 };
    {
        let sink: Sink<Ticket> = Sink { marker: 0 };
        let value = Ticket { count: &mut count };
        forward<Ticket>(&sink, value);
    }
    count.value
}
"#);
}

#[test]
fn a_field_receiver_maps_the_callers_second_parameter_to_the_callees_first() {
    run(r#"
type Relay<A, B> is { left: &Sink<A>, right: &Sink<B> };
implement<A, B> Relay<A, B> {
    fn consume_right(&self, value: B) { self.right.consume(value); }
}

fn probe() -> Int {
    let mut count = Count { value: 0 };
    {
        let left: Sink<Int> = Sink { marker: 0 };
        let right: Sink<Ticket> = Sink { marker: 1 };
        let relay: Relay<Int, Ticket> = Relay { left: &left, right: &right };
        let value = Ticket { count: &mut count };
        relay.consume_right(value);
    }
    count.value
}
"#);
}

#[test]
fn an_unknown_argument_cannot_borrow_an_unrelated_callers_witness() {
    let source = [TYPES, r#"
fn forward<T>(sink: &Sink<UnboundSlot>, value: T) { sink.consume(value); }
fn probe() -> Int {
    let mut count = Count { value: 0 };
    let sink: Sink<UnboundSlot> = Sink { marker: 0 };
    let value = Ticket { count: &mut count };
    forward<Ticket>(&sink, value);
    count.value
}
"#].join("\n");
    let ast = Parser::new(&source).parse_module().unwrap();
    for bootstrap in [false, true] {
        let error = lower(&ast, bootstrap).expect_err("missing type owner must be rejected at its declaration");
        assert!(matches!(error.kind, CodegenErrorKind::InvalidSourceSignature(ref message)
            if message.contains("unresolved nominal type 'UnboundSlot'")), "{error}");
        let span = error.span.expect("source declaration diagnostic");
        assert_eq!(&source[span.start as usize..span.end as usize], "UnboundSlot");
    }
}

#[test]
fn an_unbound_method_slot_is_refused_even_with_a_concrete_caller_slot() {
    let source = r#"
        type Reader is {};
        implement Reader { fn inspect<T, U>(&self, value: T) -> Int { U.size } }
        fn relay<A, B>(a: A, b: B) -> Int {
            let reader = Reader {};
            reader.inspect(-8)
        }
        fn probe() -> Int { relay(true, 7_i16) }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    for bootstrap in [false, true] {
        let bytes = serialize_module(&lower(&ast, bootstrap).unwrap()).unwrap();
        let module = deserialize_module(&bytes).unwrap();
        let id = module.find_function_by_name("forwarding.probe").unwrap();
        let error = Interpreter::new(Arc::new(module)).execute_function(id).unwrap_err();
        assert!(error.to_string().contains("unresolved declared type layout"), "{error}");
    }
}

#[test]
fn method_level_parameters_keep_their_declared_ids() {
    run(r#"
type Relay<A> is { first: A };
implement<A> Relay<A> {
    fn forward<B>(&self, sink: &Sink<B>, value: B) { sink.consume(value); }
}
fn probe() -> Int {
    let mut count = Count { value: 0 };
    {
        let relay: Relay<Int> = Relay { first: 0 };
        let sink: Sink<Ticket> = Sink { marker: 0 };
        let value = Ticket { count: &mut count };
        relay.forward<Ticket>(&sink, value);
    }
    count.value
}
"#);
}

#[test]
fn a_borrowed_method_argument_remains_owned_by_its_caller() {
    run(r#"
type Reader is {};
implement Reader {
    fn inspect(&self, value: &Ticket) -> Int { value.count.value }
}
fn probe() -> Int {
    let mut count = Count { value: 0 };
    {
        let reader = Reader {};
        let value = Ticket { count: &mut count };
        assert_eq(reader.inspect(&value), 0);
        assert_eq(count.value + 0, 0);
    }
    count.value
}
"#);
}

#[test]
fn inferred_local_factory_forwards_its_return_type_as_an_ownership_witness() {
    run(r#"
type Source<T> is { label: Int };
implement<T> Source<T> {
    fn acquire(factory: fn() -> T) {
        let value: T = factory();
        let owned: T = value;
        drop(owned);
    }
}

fn probe() -> Int {
    let mut count = Count { value: 0 };
    let counter = &mut count;
    let factory = || -> Ticket { Ticket { count: counter } };
    let create = factory;
    Source.acquire(create);
    count.value
}
"#);
}

#[test]
fn returned_local_constrains_its_selected_generic_factory() {
    let source = r#"
        type Stamp<T> is { owner: UInt64 };
        implement<T> Stamp<T> {
            fn blank() -> Stamp<T> { Stamp { owner: T.id } }
            fn accepts(&self, sample: T) -> Bool { self.owner == T.id }
        }
        fn build<T>(sample: T) -> Stamp<T> {
            let result = Stamp.blank();
            if !result.accepts(sample) { panic("factory lost its witness"); }
            result
        }
        fn early<T>(sample: T) -> Stamp<T> {
            if true {
                let result = Stamp.blank();
                if !result.accepts(sample) { panic("return lost its witness"); }
                return result;
            }
            build(sample)
        }
        fn shadow<T>(sample: T) -> Stamp<T> {
            let result: Stamp<Bool> = Stamp.blank();
            if result.owner != Bool.id { panic("wrong shadowed witness"); }
            let result = Stamp.blank();
            if !result.accepts(sample) { panic("wrong shadowing witness"); }
            result
        }
        fn probe() -> Int {
            let a = build(true);
            let b = early(42);
            let c = shadow(13);
            if a.owner == Bool.id && b.owner == Int.id && c.owner == Int.id { 1 } else { 0 }
        }
    "#;
    run(source);
    let mismatch = source.replace("result.accepts(sample)", "result.accepts(true)");
    let ast = Parser::new(&format!("{TYPES}\n{mismatch}")).parse_module().unwrap();
    for bootstrap in [false, true] {
        assert!(lower(&ast, bootstrap).is_err(), "a rigid caller parameter cannot be specialized to Bool");
    }
}

#[test]
fn concrete_generic_clone_keeps_its_method_witnesses() {
    run(r#"
type Handle<T> is { marker: Int };
implement<T> Handle<T> {
    fn clone(&self) -> Handle<T> {
        assert_eq(T.size, 8);
        Handle { marker: self.marker }
    }
}
fn probe() -> Int {
    let original: Handle<Int> = Handle { marker: 1 };
    let copied = original.clone();
    copied.marker
}
"#);
}

#[test]
fn dynamic_calls_keep_the_same_witnesses_as_direct_generic_methods() {
    use verum_vbc::{Instruction, Reg, RegRange};
    use verum_vbc::bytecode::{fixup_jump_offsets, jump_offsets_to_instr_indices};
    let source = r#"
        type Handle<T> is { marker: Int };
        implement<T> Handle<T> {
            fn clone(&self) -> Handle<T> {
                assert_eq(T.size, 8);
                Handle { marker: self.marker }
            }
        }
        fn probe() -> Int {
            let original: Handle<Int> = Handle { marker: 73 };
            let copied = original.clone();
            copied.marker
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    for bootstrap in [false, true] {
        let mut module = lower(&ast, bootstrap).unwrap();
        let entry = module.find_function_by_name("forwarding.probe").unwrap();
        let descriptor = module.get_function(entry).unwrap();
        let start = descriptor.bytecode_offset as usize;
        let end = start + descriptor.bytecode_length as usize;
        verum_vbc::validate::validate_module(&module).unwrap();
        let mut original = verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end]).unwrap();
        jump_offsets_to_instr_indices(&mut original);
        // This straight-line probe has a cleanup path. Its branches must
        // still reach the same instructions after splitting the call. An
        // edge to the call itself must land on the witness first.
        let call = original.iter().position(|op| matches!(op, Instruction::CallG { .. })).unwrap();
        let relocated = |pc: usize| (pc + usize::from(pc > call)) as i32;
        for (pc, instruction) in original.iter_mut().enumerate() {
            if let Instruction::Jmp { offset }
                | Instruction::JmpIf { offset, .. }
                | Instruction::JmpNot { offset, .. }
                | Instruction::JmpCmp { offset, .. }
                | Instruction::TryBegin { handler_offset: offset } = instruction
            {
                let target = pc.checked_add_signed(*offset as isize).unwrap();
                *offset = relocated(target) - relocated(pc);
            }
        }
        let mut body = verum_common::List::new();
        let mut replaced = 0;
        for instruction in original {
            if let Instruction::CallG { dst, func_id, type_args, args } = instruction {
                let callee = module.get_function(verum_vbc::FunctionId(func_id)).unwrap();
                assert_eq!(module.get_string(callee.params[0].name), Some("self"));
                assert_eq!(args.count, 1);
                body.push(Instruction::SetCallWitness { type_args });
                body.push(Instruction::CallM {
                    dst,
                    receiver: args.start,
                    method_id: callee.name.0,
                    args: RegRange { start: Reg(args.start.0 + 1), count: 0 },
                });
                replaced += 1;
            } else {
                body.push(instruction);
            }
        }
        assert_eq!(replaced, 1, "exercise both supported call encodings");
        fixup_jump_offsets(&mut body);
        let start = module.bytecode.len() as u32;
        let length = verum_vbc::bytecode::encode_instructions(&body, &mut module.bytecode) as u32;
        let descriptor = module.functions.iter_mut().find(|f| f.id == entry).unwrap();
        descriptor.bytecode_offset = start;
        descriptor.bytecode_length = length;
        descriptor.instructions = Some(body.into());
        descriptor.value_uses = None;
        let module = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        verum_vbc::validate::validate_module(&module).unwrap();
        let result = Interpreter::new(Arc::new(module)).execute_function(entry).unwrap();
        assert_eq!(result.try_as_i64(), Some(73));
    }
}
