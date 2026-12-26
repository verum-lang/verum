//! T1563: declared callable types cross the native slot ABI without losing bits.
use std::sync::Arc;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::context::Context;
use verum_llvm::values::AnyValue;
use verum_vbc::{codegen::VbcCodegen, interpreter::Interpreter, module::VbcModule};
#[path = "support/native_library.rs"]
mod native_library;

fn compile(source: &str) -> VbcModule {
    let ast = Parser::new(source).parse_module().expect("parse source");
    VbcCodegen::new().compile_module(&ast).expect("source VBC")
}

fn with_native(module: &VbcModule, check: impl FnOnce(&libloading::Library)) {
    native_library::with_library(module, &[("probe", "invoke_probe")], check);
}

fn check_float(source: &str, expected: f64) {
    let module = compile(source);
    let function = module.find_function_by_name("probe").expect("probe");
    let interpreted = Interpreter::new(Arc::new(module.clone()))
        .execute_function(function)
        .expect("interpreter")
        .as_f64();
    assert_eq!(interpreted, expected, "interpreter control");
    with_native(&module, |engine| {
        // SAFETY: the source probe is a zero-argument function returning Float.
        let actual = unsafe {
            engine
                .get::<unsafe extern "C" fn() -> f64>(b"invoke_probe")
                .unwrap()()
        };
        assert_eq!(actual, expected, "native callback arithmetic");
    });
}

#[test]
fn direct_float_and_f32_calls_are_controls() {
    for ty in ["Float", "Float32"] {
        check_float(
            &format!(
                "fn half(x: {ty}) -> {ty} {{ x / 2.0 }} fn probe() -> Float {{ half(6.5) + 0.125 }}"
            ),
            3.375,
        );
    }
}

#[test]
fn named_float_function_value_preserves_arguments_and_result() {
    check_float(
        "fn half(x: Float) -> Float { x / 2.0 } fn probe() -> Float { let f: fn(Float) -> Float = half; f(6.5) + 0.125 }",
        3.375,
    );
}

#[test]
fn named_f32_function_value_preserves_arguments_and_result() {
    check_float(
        "fn half(x: Float32) -> Float32 { x / 2.0 } fn probe() -> Float { let f: fn(Float32) -> Float32 = half; f(6.5) + 0.125 }",
        3.375,
    );
}

#[test]
fn noncapturing_float_lambda_preserves_arguments_and_result() {
    check_float(
        "fn probe() -> Float { let f = |x: Float| -> Float { x / 2.0 }; f(6.5) + 0.125 }",
        3.375,
    );
}

#[test]
fn noncapturing_f32_lambda_preserves_arguments_and_result() {
    check_float(
        "fn probe() -> Float { let f = |x: Float32| -> Float32 { x / 2.0 }; f(6.5) + 0.125 }",
        3.375,
    );
}

#[test]
fn capturing_float_lambda_preserves_environment_arguments_and_result() {
    check_float(
        "fn probe() -> Float { let bias = 0.375; let f = |x: Float| -> Float { x / 2.0 + bias }; f(6.5) + 0.125 }",
        3.75,
    );
}

#[test]
fn capturing_f32_lambda_preserves_environment_arguments_and_result() {
    check_float(
        "fn probe() -> Float { let bias = 0.375; let f = |x: Float32| -> Float32 { x / 2.0 + bias }; f(6.5) + 0.125 }",
        3.75,
    );
}

#[test]
fn int_bool_and_unit_callables_keep_their_behavior() {
    let module = compile(
        r#"
        fn negate(x: Bool) -> Bool { !x }
        fn increment(x: Int) -> Int { x + 5 }
        fn empty() { }
        fn probe() -> Int {
            let n: fn(Bool) -> Bool = negate;
            let i: fn(Int) -> Int = increment;
            let u: fn() = empty;
            u();
            if n(false) { i(32) } else { 99 }
        }
    "#,
    );
    let function = module.find_function_by_name("probe").unwrap();
    assert_eq!(
        Interpreter::new(Arc::new(module.clone()))
            .execute_function(function)
            .unwrap()
            .as_i64(),
        37
    );
    with_native(&module, |engine| {
        // SAFETY: exact zero-argument Int source signature.
        assert_eq!(
            unsafe {
                engine
                    .get::<unsafe extern "C" fn() -> i64>(b"invoke_probe")
                    .unwrap()()
            },
            37
        );
    });
}

#[test]
fn text_callable_copies_owned_arguments_and_preserves_content() {
    for callback in [
        "let f: fn(Text) -> Text = echo;",
        "let f = |x: Text| -> Text { x };",
    ] {
        let source = format!(r#"
            fn echo(x: Text) -> Text {{ x }}
            fn probe() -> Int {{
                {callback}
                let text = "callback text";
                {{
                    let returned = f(text);
                    if returned != "callback text" {{ return 1; }}
                }}
                if text == "callback text" {{ 73 }} else {{ 2 }}
            }}
        "#);
        let module = compile(&source);
        let function = module.find_function_by_name("probe").unwrap();
        let mut interpreter = Interpreter::new(Arc::new(module.clone()));
        assert_eq!(interpreter.execute_function(function).unwrap().as_i64(), 73);
        with_native(&module, |engine| {
            // SAFETY: the exported adapter has the source's zero-argument Int ABI.
            let probe = unsafe { engine.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe") }.unwrap();
            assert_eq!(unsafe { probe() }, 73);
        });
    }
}

#[test]
fn typed_float_callback_keeps_signature_when_passed_to_another_function() {
    for ty in ["Float", "Float32"] {
        check_float(
            &format!(
                r#"
            fn apply(f: fn({ty}) -> {ty}) -> Float {{ f(6.5) + 0.125 }}
            fn probe() -> Float {{
                let bias = 0.375;
                apply(|x: {ty}| -> {ty} {{ x / 2.0 + bias }})
            }}
        "#
            ),
            3.75,
        );
    }
}

#[test]
fn typed_bool_lambda_keeps_argument_and_result() {
    let module = compile(
        "fn probe() -> Int { let f = |x: Bool| -> Bool { !x }; if f(false) { 37 } else { 99 } }",
    );
    let probe = module.find_function_by_name("probe").unwrap();
    assert_eq!(
        Interpreter::new(Arc::new(module.clone()))
            .execute_function(probe)
            .unwrap()
            .as_i64(),
        37
    );
    with_native(&module, |engine| {
        // SAFETY: exact zero-argument Int source signature.
        assert_eq!(
            unsafe {
                engine
                    .get::<unsafe extern "C" fn() -> i64>(b"invoke_probe")
                    .unwrap()()
            },
            37
        );
    });
}

#[test]
fn adapter_preserves_target_calling_convention_and_exposes_slot_convention() {
    use verum_codegen::llvm::{context::FunctionContext, instruction::lower_instruction};
    use verum_vbc::{
        instruction::{Instruction, Reg},
        module::FunctionDescriptor,
    };
    for generated_closure in [false, true] {
        let context = Context::create();
        let native = context.create_module("calling_convention");
        let ptr = context.ptr_type(Default::default());
        let i64_type = context.i64_type();
        let name = if generated_closure {
            "owner$closure$0"
        } else {
            "target"
        };
        let target_type = if generated_closure {
            // Shape already matches the slot ABI. Nondefault convention must
            // still receive an adapter instead of taking the shape fast path.
            i64_type.fn_type(&[ptr.into(), i64_type.into()], false)
        } else {
            context
                .f64_type()
                .fn_type(&[context.f64_type().into()], false)
        };
        let target = native.add_function(name, target_type, None);
        target.set_call_conventions(8); // LLVM fastcc, independent of host ABI.
        let caller = native.add_function("make", ptr.fn_type(&[], false), None);
        let mut vbc = VbcModule::new("calling_convention".into());
        let descriptor = FunctionDescriptor::new(vbc.intern_string(name));
        vbc.add_function(descriptor);
        let mut ctx = FunctionContext::with_vbc_module(&context, &native, &vbc, caller, "make");
        ctx.set_func_id_map(Arc::new([(0, target)].into_iter().collect()));
        ctx.builder()
            .position_at_end(context.append_basic_block(caller, "entry"));
        lower_instruction(
            &mut ctx,
            &Instruction::NewClosure {
                owns_captures: false,
                lexical_types: Vec::new(),
                dst: Reg(0),
                func_id: 0,
                captures: Default::default(),
                capture_types: None,
            },
        )
        .expect("emit callable");
        ctx.builder()
            .build_return(Some(&ctx.get_register(0).unwrap()))
            .unwrap();
        let adapter = native
            .get_function(&format!("{name}$trampoline$"))
            .expect("adapter");
        assert_eq!(adapter.get_call_conventions(), 0, "outward value-slot ABI");
        let ir = adapter.print_to_string();
        assert!(ir.to_str().unwrap().contains("call fastcc"), "{ir}");
        native.verify().expect("valid calling-convention IR");
    }
}

#[test]
fn shared_capture_ownership_refuses_before_native_allocation_in_lenient_mode() {
    for discipline in ["affine", "linear"] {
        for mutable in ["", "mut "] {
            let source = format!("type {discipline} Token is {{ value: Int }}; fn probe() -> Int {{ let {mutable}token: Token = Token {{ value: 7 }}; let call = || token.value; call() }}");
            let module = compile(&source);
            let context = Context::create();
            let mut lower = VbcToLlvmLowering::new(&context, LoweringConfig::debug("capture_refusal").with_debug_info(false));
            lower.lower_module(&module).unwrap();
            let probe = lower.module().get_function("probe").unwrap();
            assert!(probe.verify(true));
            let ir = probe.print_to_string().to_string();
            assert!(ir.contains("call void @verum_panic"), "missing executable refusal: {ir}");
            let entry = probe.get_basic_blocks().iter().map(|block| block.get_instructions().map(|i| i.print_to_string().to_string()).collect::<Vec<_>>().join("\n")).find(|block| block.contains("call void @verum_panic")).unwrap();
            assert!(entry.contains("unreachable"), "refusal must terminate before closure allocation: {entry}");
            assert!(!ir.contains("$closure$"), "no callable may be constructed before refusal: {ir}");
        }
    }
}

#[test]
fn generic_creator_uses_specialized_capture_ownership_in_native_code() {
    let module = specialize_closures(compile("fn make<T>(value: T) -> fn() -> T { || value } fn probe() -> Int { let first = make(7); let second = make(13); first() + second() }"));
    with_native(&module, |engine| {
        let actual = unsafe { engine.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap()() };
        assert_eq!(actual, 20);
    });
}

fn specialize_closures(mut module: VbcModule) -> VbcModule {
    use verum_vbc::mono::{InstantiationGraph, discover_call_instantiations, monomorphize_minimal};
    let mut graph = InstantiationGraph::new();
    for function in &mut module.functions { function.is_generic = !function.type_params.is_empty(); }
    for function in &module.functions {
        let body = verum_vbc::bytecode::decode_instructions(&module.bytecode[function.bytecode_offset as usize..(function.bytecode_offset + function.bytecode_length) as usize]).unwrap();
        discover_call_instantiations(&module, &body, function.func_id_base, &mut graph).unwrap();
    }
    assert!(!graph.is_empty());
    monomorphize_minimal(module, &graph).unwrap().module
}

// The generic disposal boundary is bytecode; constructors, Drop bodies and
// counter observations are compiled source. This isolates backend cleanup from
// select's separate source integration coverage.
fn compile_cleanup_source(source: &str) -> VbcModule {
    use verum_ast::ItemKind;
    use verum_vbc::codegen::ItemFailurePolicy;
    let mut protocols = Parser::new(include_str!("../../../core/base/protocols.vr"))
        .parse_module().expect("actual Drop declaration");
    protocols.items.retain(|item| matches!(&item.kind,
        ItemKind::Module(declaration) if declaration.items.is_none())
        || item.kind.type_or_protocol_name().is_some_and(|name| name.as_str() == "Drop"));
    assert_eq!(protocols.items.len(), 2, "source header and the complete Drop protocol");
    let ast = Parser::new(&format!("mount core.base.protocols.Drop;\n{source}"))
        .parse_module().expect("cleanup source");
    let mut compiler = VbcCodegen::new();
    compiler.collect_unit_declarations(&[&protocols, &ast]).unwrap();
    compiler.compile_unit_items(&[&protocols, &ast], ItemFailurePolicy::Strict).unwrap();
    compiler.finalize_module_from_state().unwrap()
}

#[test]
fn final_generic_variant_fields_reach_their_owning_native_destinations() {
    let source = include_str!("../../verum_vbc/tests/fixtures/forward_owned_variant.vr");
    let module = specialize_closures(compile_cleanup_source(source));
    let image = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&image).unwrap();
    for mut module in [module, decoded] {
        for function in &mut module.functions {
            let start = function.bytecode_offset as usize;
            let end = start + function.bytecode_length as usize;
            let mut body = verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end]).unwrap();
            verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut body);
            function.instructions = Some(body);
        }
        with_native(&module, |library| {
            // SAFETY: the generated adapter has probe's zero-argument Int signature.
            let result = unsafe { library.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap()() };
            assert_eq!(result, 73);
        });
    }
}

fn typed_cleanup_module(body: &str) -> VbcModule {
    use verum_vbc::{Instruction, bytecode::encode_instruction, instruction::Reg};
    let mut module = compile_cleanup_source(&format!(r#"
type Maybe<T> is None | Some(T);
type Guard is {{ drops: &mut Int, marker: Int }};
implement Drop for Guard {{ fn drop(&mut self) {{ *self.drops = *self.drops + 1; }} }}
fn dispose<T>(value: T) {{}}
{body}
"#));
    let id = module.find_function_by_name("dispose").unwrap();
    let ty = module.get_function(id).unwrap().semantic_parameter_types().unwrap()[0].clone().unwrap();
    let start = module.bytecode.len() as u32;
    encode_instruction(&Instruction::DropTyped { src: Reg(0), type_ref: ty }, &mut module.bytecode);
    encode_instruction(&Instruction::RetV, &mut module.bytecode);
    let end = module.bytecode.len() as u32;
    let function = module.functions.iter_mut().find(|function| function.id == id).unwrap();
    function.bytecode_offset = start;
    function.bytecode_length = end - start;
    function.instructions = None;
    let image = verum_vbc::serialize::serialize_module(&module).unwrap();
    let mut module = verum_vbc::deserialize::deserialize_module_validated(&image).unwrap();
    // The production vbc_mono phase materializes archive bodies before LLVM.
    for function in &mut module.functions {
        if function.instructions.is_none() && function.bytecode_length != 0 {
            let start = function.bytecode_offset as usize;
            let end = start + function.bytecode_length as usize;
            let mut instructions = verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end]).unwrap();
            verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut instructions);
            function.instructions = Some(instructions);
        }
    }
    specialize_closures(module)
}

fn check_cleanup(body: &str, expected: i64) {
    let module = typed_cleanup_module(body);
    let entry = module.find_function_by_name("probe").unwrap();
    assert_eq!(Interpreter::new(Arc::new(module.clone())).execute_function(entry).unwrap().as_i64(), expected);
    with_native(&module, |engine| {
        let actual = unsafe { engine.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap()() };
        assert_eq!(actual, expected, "native typed destruction");
    });
}

#[test]
fn replacing_an_affine_referent_retires_the_old_value_before_scope_exit() {
    let module = compile_cleanup_source(include_str!(
        "../../verum_vbc/tests/fixtures/referent_replacement.vr"
    ));
    with_native(&module, |library| {
        // SAFETY: the compiled probe takes no arguments and returns a Verum Int.
        let probe = unsafe { library.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap() };
        assert_eq!(unsafe { probe() }, 733);
    });
}

#[test]
fn replacement_through_a_reference_preserves_owned_text() {
    let module = compile(include_str!(
        "../../verum_vbc/tests/fixtures/text_referent_replacement.vr"
    ));
    with_native(&module, |library| {
        // SAFETY: probe is a nullary Verum function returning Int.
        let probe = unsafe { library.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap() };
        assert_eq!(unsafe { probe() }, 73);
    });
}

#[test]
fn copying_a_record_preserves_independent_associated_storage() {
    let source = r#"
        type Producer is protocol { type Output; };
        type Source is ();
        type Receipt is { number: Int };
        implement Producer for Source { type Output = Receipt; }
        type Slot<P: Producer> is { producer: P, value: P.Output };
        fn change(receipt: &mut Receipt) { receipt.number = 3; }
        fn probe() -> Int {
            let original: Slot<Source> = Slot { producer: Source(), value: Receipt { number: 7 } };
            let mut second = original;
            change(&mut second.value);
            original.value.number * 10 + second.value.number
        }
    "#;
    let module = compile(source);
    let probe = module.find_function_by_name("probe").unwrap();
    let interpreted = Interpreter::new(Arc::new(module.clone())).execute_function(probe).unwrap();
    assert_eq!(interpreted.try_as_i64(), Some(73));
    with_native(&module, |library| {
        // SAFETY: the compiled probe takes no arguments and returns a Verum Int.
        let probe = unsafe { library.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap() };
        assert_eq!(unsafe { probe() }, 73);
    });
}

#[test]
fn typed_cleanup_native_owned_generic_sum_and_record() {
    check_cleanup(r#"
type Packet<T> is Empty | Held(T);
type Envelope<T> is { value: T };
fn probe() -> Int {
    let mut drops = 0;
    dispose<Maybe<Guard>>(Maybe.Some(Guard { drops: &mut drops, marker: 17 }));
    dispose<Packet<Envelope<Guard>>>(Packet.Held(Envelope { value: Guard { drops: &mut drops, marker: 29 } }));
    drops
}
"#, 2);
}

#[test]
fn typed_cleanup_native_borrowed_raw_and_inactive_variants() {
    check_cleanup(r#"
type Packet<T> is Number(Int) | Held(T);
fn probe() -> Int {
    let mut drops = 0;
    let guard = Guard { drops: &mut drops, marker: 41 };
    dispose<Maybe<&Guard>>(Maybe.Some(&guard));
    dispose<Maybe<&unsafe Guard>>(Maybe.Some(&guard as &unsafe Guard));
    dispose<Maybe<Guard>>(Maybe.None);
    dispose<Packet<Guard>>(Packet.Number(27));
    assert(drops == 0);
    guard.marker
}
"#, 41);
}

#[test]
fn typed_cleanup_native_generic_drop_body_is_discovered() {
    check_cleanup(r#"
type Envelope<T> is { drops: &mut Int, value: T };
implement<T> Drop for Envelope<T> { fn drop(&mut self) { *self.drops = *self.drops + 1; } }
fn probe() -> Int {
    let mut drops = 0;
    dispose<Maybe<Envelope<Int>>>(Maybe.Some(Envelope { drops: &mut drops, value: 23 }));
    dispose<Maybe<Envelope<Bool>>>(Maybe.Some(Envelope { drops: &mut drops, value: true }));
    drops
}
"#, 2);
}

#[test]
fn typed_cleanup_native_missing_receipt_cannot_fall_back_to_a_named_body() {
    let mut module = typed_cleanup_module(r#"
type Envelope<T> is { drops: &mut Int, value: T };
implement<T> Drop for Envelope<T> { fn drop(&mut self) { *self.drops = *self.drops + 1; } }
fn probe() -> Int {
    let mut drops = 0;
    dispose<Maybe<Envelope<Int>>>(Maybe.Some(Envelope { drops: &mut drops, value: 23 }));
    drops
}

"#);
    let drop = module.find_function_by_name("Envelope.drop").unwrap();
    let count = module.specializations.len();
    module.specializations.retain(|receipt| receipt.generic_fn != drop);
    assert_eq!(module.specializations.len() + 1, count);
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(&context, LoweringConfig::debug("missing_drop").with_debug_info(false));
    let error = lower.lower_module(&module).expect_err("missing receipt must refuse even with the body present");
    assert!(error.to_string().contains("no exact native destructor specialization"), "{error}");
}

#[test]
fn typed_cleanup_native_missing_payload_declaration_is_a_compile_error() {
    let mut module = typed_cleanup_module(r#"
fn probe() -> Int {
    let mut drops = 0;
    dispose<Maybe<Guard>>(Maybe.Some(Guard { drops: &mut drops, marker: 41 }));
    drops
}
"#);
    let owner = module.types.iter().find(|ty| module.get_string(ty.name) == Some("Maybe")).unwrap().id;
    let payload = module.types.iter_mut().find(|ty| ty.id == owner).unwrap()
        .variants.iter_mut().find(|variant| variant.arity == 1).unwrap();
    payload.fields[0].declaration_type = None;
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(&context, LoweringConfig::debug("missing_drop_field").with_debug_info(false));
    let error = lower.lower_module(&module).expect_err("missing ownership evidence must refuse compilation");
    assert!(error.to_string().contains("field lacks declaration evidence"), "{error}");
}

fn check_native_select_cleanup(body: &str, expected: i64) {
    let module = compile_cleanup_source(&format!(r#"
type Poll<T> is Ready(T) | Pending;
type Waker is {{ marker: Int }};
type Context is {{ waker: &Waker }};
implement Context {{ fn from_waker(waker: &Waker) -> Context {{ Context {{ waker: waker }} }} }}
fn noop_waker() -> Waker {{ Waker {{ marker: 0 }} }}
type Thread is ();
implement Thread {{ fn yield_now() {{}} }}
type Future is protocol {{ type Output; fn poll(&mut self, cx: &mut Context) -> Poll<Self.Output>; }};
{body}
"#));
    let entry = module.find_function_by_name("probe").unwrap();
    assert_eq!(Interpreter::new(Arc::new(module.clone())).execute_function(entry).unwrap().as_i64(), expected);
    with_native(&module, |engine| {
        let actual = unsafe { engine.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap()() };
        assert_eq!(actual, expected, "native select owned cleanup");
    });
}

#[test]
fn typed_cleanup_native_select_drops_temporary_futures_before_arm_body() {
    check_native_select_cleanup(r#"
type Tracked is { drops: &mut Int, pending: Bool };
implement Drop for Tracked { fn drop(&mut self) { *self.drops = *self.drops + 1; } }
implement Future for Tracked {
    type Output = Int;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> {
        if self.pending { Poll.Pending } else { Poll.Ready(5) }
    }
}
async fn probe() -> Int {
    let mut drops = 0;
    select biased {
        a = Tracked { drops: &mut drops, pending: true }.await => 1000,
        b = Tracked { drops: &mut drops, pending: false }.await => drops,
    }
}
"#, 2);
}

#[test]
fn typed_cleanup_native_select_drops_nonmatching_owned_output() {
    check_native_select_cleanup(r#"
type Maybe<T> is None | Some(T);
type Guard is { drops: &mut Int };
implement Drop for Guard { fn drop(&mut self) { *self.drops = *self.drops + 1; } }
type Maker is { drops: &mut Int };
implement Future for Maker {
    type Output = Maybe<Guard>;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Maybe<Guard>> {
        Poll.Ready(Maybe.Some(Guard { drops: self.drops }))
    }
}
async fn probe() -> Int {
    let mut drops = 0;
    select biased { Maybe.None = Maker { drops: &mut drops }.await => 1000, else => drops }
}
"#, 1);
}

#[test]
fn escaping_nested_generic_closures_specialize_native_environments() {
    let module = specialize_closures(compile("fn make<T>(value: T) -> fn() -> T { || { let inner = || value; inner() } } fn probe() -> Int { let first = make(17); let second = make(true); if second() { first() } else { 0 } }"));
    with_native(&module, |engine| {
        let actual = unsafe { engine.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap()() };
        assert_eq!(actual, 17);
    });
}

#[test]
fn lexical_types_without_value_captures_specialize_native_scalar_abi() {
    let module = specialize_closures(compile("fn make<T>() -> fn(T) -> T { |value: T| -> T { value } } fn probe() -> Float { let f = make<Float>(); f(17.25) }"));
    with_native(&module, |engine| {
        let actual = unsafe { engine.get::<unsafe extern "C" fn() -> f64>(b"invoke_probe").unwrap()() };
        assert_eq!(actual, 17.25);
    });
}

#[test]
fn nested_closure_parameter_capture_keeps_its_declared_native_type() {
    let module = specialize_closures(compile("fn make<T>() -> fn(T) -> T { |value: T| -> T { let inner = || value; inner() } } fn probe() -> Float { let f = make<Float>(); f(17.25) }"));
    let entry = module.find_function_by_name("probe").unwrap();
    assert_eq!(Interpreter::new(Arc::new(module.clone())).execute_function(entry).unwrap().as_f64(), 17.25);
    with_native(&module, |engine| {
        let actual = unsafe { engine.get::<unsafe extern "C" fn() -> f64>(b"invoke_probe").unwrap()() };
        assert_eq!(actual, 17.25);
    });
}

#[test]
fn generic_receiver_field_capture_preserves_its_native_declaration() {
    let module = specialize_closures(compile("type Cell<T> is { value: T }; implement<T> Cell<T> { fn make(&self) -> fn() -> T { let value = self.value; || value } } fn probe() -> Float { let cell: Cell<Float> = Cell { value: 17.25 }; let f = cell.make(); f() }"));
    let entry = module.find_function_by_name("probe").unwrap();
    assert_eq!(Interpreter::new(Arc::new(module.clone())).execute_function(entry).unwrap().as_f64(), 17.25);
    with_native(&module, |engine| {
        let actual = unsafe { engine.get::<unsafe extern "C" fn() -> f64>(b"invoke_probe").unwrap()() };
        assert_eq!(actual, 17.25);
    });
}

#[test]
fn documented_shared_environments_execute_in_both_tiers() {
    for (source, expected) in [
        ("fn probe() -> Int { let value: Int = 7; let f = || value; f() }", 7),
        ("fn probe() -> Int { let mut value: Int = 7; let f = || { value = value + 1; value }; f(); f() }", 9),
    ] {
        let module = compile(source);
        assert_eq!(Interpreter::new(Arc::new(module.clone())).execute_function(module.find_function_by_name("probe").unwrap()).unwrap().as_i64(), expected);
        with_native(&module, |engine| {
            assert_eq!(unsafe { engine.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap()() }, expected);
        });
    }
}

#[test]
fn captured_missing_targets_cannot_become_lenient_fallback_bodies() {
    use verum_vbc::{
        Instruction,
        bytecode::{decode_instructions, encode_instructions_with_fixup, jump_offsets_to_instr_indices},
    };
    // The conditional branch must cross the operand whose varint grows.
    let original = compile(
        "fn probe() -> Int { let value: Int = 7; if value == 7 { let f = || value; f() } else { 9 } }",
    );
    let image = verum_vbc::serialize::serialize_module(&original).unwrap();
    let original = verum_vbc::deserialize::deserialize_module_validated(&image).unwrap();
    let probe = original.find_function_by_name("probe").unwrap();
    let mut vm = Interpreter::try_new_validated(original.clone().into()).unwrap();
    assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(7));
    with_native(&original, |library| {
        // SAFETY: the adapter exports probe's nullary Int ABI.
        let probe = unsafe { library.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap() };
        assert_eq!(unsafe { probe() }, 7);
    });
    for target in [0x7FFF_FFFF, 0x2000_0000] {
        let mut module = original.clone();
        module.bytecode.clear();
        let mut changed = 0;
        for function in &mut module.functions {
            let start = function.bytecode_offset as usize;
            let end = start + function.bytecode_length as usize;
            let mut body = decode_instructions(&original.bytecode[start..end]).unwrap();
            // Recover instruction-relative edges while the original widths still apply.
            jump_offsets_to_instr_indices(&mut body);
            for pc in 0..body.len() {
                let Instruction::NewClosure { func_id, captures, .. } = &mut body[pc] else { continue };
                if captures.is_empty() { continue; }
                assert_eq!(function.id, probe);
                assert_ne!(*func_id, target);
                *func_id = target;
                changed += 1;
                assert!(body[..pc].iter().enumerate().any(|(from, op)| match op {
                    Instruction::JmpIf { offset, .. } | Instruction::JmpNot { offset, .. }
                    | Instruction::JmpCmp { offset, .. } => from as i32 + *offset > pc as i32,
                    _ => false,
                }), "the jump must span the changed closure");
            }
            let offset = module.bytecode.len();
            let size = encode_instructions_with_fixup(&body, &mut module.bytecode);
            if function.id == probe {
                assert!(size > end - start, "missing target must widen the instruction");
            }
            let mut decoded = decode_instructions(&module.bytecode[offset..]).unwrap();
            jump_offsets_to_instr_indices(&mut decoded);
            assert_eq!(decoded, body, "wire and cached branch targets must agree");
            function.bytecode_offset = offset as u32;
            function.bytecode_length = size as u32;
            function.instructions = Some(body);
        }
        assert_eq!(changed, 1);
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(&context, LoweringConfig::debug("missing_capture_target").with_debug_info(false));
        let error = lower.lower_module(&module).unwrap_err();
        assert!(matches!(&error,
            verum_codegen::llvm::LlvmLoweringError::UnprovenCallableEnvironment(reason)
            if reason.as_str() == format!("captured closure target {target} has no declaration")
        ), "{error}");
    }
}

#[test]
fn bound_methods_select_each_implementation_instantiation_in_native_code() {
    let mut module = compile(include_str!(
        "../../verum_vbc/tests/fixtures/bound_receiver.vr"
    ));
    module.resolve_protocol_dispatch();
    let mut module = specialize_closures(module);
    module.resolve_protocol_dispatch();
    let method = module.find_function_by_name("Cell.width").unwrap();
    for ty in [verum_vbc::types::TypeId::U8, verum_vbc::types::TypeId::INT] {
        assert!(
            module
                .specialized_function_id(method, &[verum_vbc::types::TypeRef::Concrete(ty)])
                .is_some(),
            "missing implementation specialization for {ty:?}"
        );
    }
    with_native(&module, |engine| {
        let probe = unsafe {
            engine
                .get::<unsafe extern "C" fn() -> i64>(b"invoke_probe")
                .unwrap()
        };
        assert_eq!(unsafe { probe() }, 108);
    });
}
