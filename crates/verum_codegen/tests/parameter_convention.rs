//! Native calls need the actual selected body convention; callable cleanup refuses.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    Instruction, VbcModule, codegen::VbcCodegen, deserialize::deserialize_module, serialize::serialize_module,
};
#[path = "support/native_library.rs"]
mod native_library;

fn compile(source: &str) -> verum_vbc::VbcModule {
    let module = VbcCodegen::new()
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap();
    let mut wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    for function in &mut wire.functions {
        let start = function.bytecode_offset as usize;
        let mut instructions = verum_vbc::bytecode::decode_instructions(
            &wire.bytecode[start..start + function.bytecode_length as usize],
        )
        .unwrap();
        verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut instructions);
        function.instructions = Some(instructions);
    }
    wire
}
#[test]
fn native_mixed_parameter_convention_is_refused_before_emission_of_the_call() {
    let mut module = compile("fn take(value: Int) -> Int { value } fn main() -> Int { take(73) }");
    let take = module.find_function_by_name("take").unwrap();
    let main = module.find_function_by_name("main").unwrap();
    let function = module
        .functions
        .iter_mut()
        .find(|function| function.id == take)
        .unwrap();
    function.owned_value_parameters = false;
    function.value_uses = None;
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("mixed_convention").with_debug_info(false),
    );
    let error = lowering.lower_module(&module).unwrap_err();
    assert!(
        error.to_string().contains(&format!(
            "incompatible owned parameter calling conventions: main [#{}] calls take [#{}]", main.0, take.0
        )),
        "{error}"
    );
}

#[test]
fn annotated_source_bodies_own_their_parameters_on_both_sides_of_a_call() {
    let module = compile(r#"
        type Cell is { value: Int };
        implement Cell {
            @intrinsic("annotated_static") fn fresh(value: Int) -> Self { Cell { value } }
            @intrinsic("annotated_method") fn read(&self) -> Int { self.value }
        }
        @intrinsic("annotated_source") fn adjust(mut cell: Cell) -> Int {
            cell.value = cell.value + 1;
            cell.read()
        }
        fn probe() -> Int {
            let cell = Cell.fresh(31);
            let adjusted = adjust(cell);
            cell.value * 100 + adjusted
        }
    "#);
    let entry = module.find_function_by_name("probe").unwrap();
    let result = verum_vbc::interpreter::Interpreter::new(module.clone().into())
        .execute_function(entry).unwrap();
    assert_eq!(result.try_as_i64(), Some(3132));
    native_library::with_library(&module, &[("probe", "invoke_probe")], |library| {
        // SAFETY: the generated adapter exports the nullary Int signature under this name.
        let result = unsafe { library.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe").unwrap()() };
        assert_eq!(result, 3132);
    });
}

#[test]
fn native_eager_async_calls_share_the_emitted_parameter_convention() {
    for source in [
        "async fn answer(value:Int)->Int {value} fn main()->Int {answer(73)}",
        "fn answer(value:Int)->Int {value} async fn main()->Int {answer(73)}",
        "async fn answer()->Int {73} fn main()->Int {async {answer().await}}",
        "type Cell is {value:Int}; async fn alter(mut value:Cell) {value.value=0;} fn main()->Int {let original=Cell{value:73}; alter(original); original.value}",
    ] {
        let module = compile(source);
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context, LoweringConfig::debug("eager_convention").with_debug_info(false),
        );
        lowering.lower_module(&module).unwrap();
        lowering.module().verify().unwrap();
    }
}

#[test]
fn native_callable_cleanup_has_an_explicit_executable_refusal() {
    let module = compile(
        "fn known() -> Int { 73 } fn dispose(selected: fn() -> Int) {} fn main() -> Int { dispose(known); 73 }",
    );
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("callable_cleanup").with_debug_info(false),
    );
    lowering.lower_module(&module).unwrap();
    lowering.module().verify().unwrap();
    let ir = lowering.module().print_to_string().to_string();
    assert!(
        ir.contains(
            "native callable cleanup requires a producer-issued environment ownership receipt"
        ),
        "{ir}"
    );
    let body = lowering
        .module()
        .get_function("dispose")
        .unwrap()
        .print_to_string()
        .to_string();
    assert!(body.contains("unreachable"), "{body}");
}

const INVALID_FORMATION: &str = "stored callable has no compatible live formation";
const UNPROVED_ENTRY: &str = "native indirect call requires a producer-issued parameter convention";

/// The guard terminates the native process. A Rust panic, a signal, a missing
/// --exact test or a diagnostic followed by a normal return must all fail.
fn expect_refusal(test: &str, case: &str, diagnostic: &str, invoke: impl FnOnce()) {
    const CHILD: &str = "VERUM_TEST_NATIVE_CALLBACK_REFUSAL";
    if let Some(requested) = std::env::var_os(CHILD) {
        if requested == case {
            invoke();
            panic!("invalid callback unexpectedly returned");
        }
        return;
    }
    let selected = match module_path!().split_once("::") {
        Some((_, path)) => format!("{path}::{test}"),
        None => test.to_owned(),
    };
    let mut command = std::process::Command::new(std::env::current_exe().unwrap());
    // Keep libtest from wrapping the child's native exit status in another subprocess.
    #[cfg(panic = "abort")]
    command.args(["-Z", "unstable-options", "--force-run-in-process"]);
    let output = command
        .args(["--exact", &selected, "--nocapture"])
        .env(CHILD, case)
        .output()
        .unwrap();
    let stderr = verum_common::Text::from_utf8_lossy(&output.stderr);
    let stdout = verum_common::Text::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(134), "{case}: {stdout}\n{stderr}");
    assert!(stderr.contains(&format!("PANIC: {diagnostic}")), "{case}: {stderr}");
}

fn native_result(module: &VbcModule, name: &str) -> i64 {
    let mut result = None;
    native_library::with_library(module, &[(name, "checked_probe")], |image| {
        // SAFETY: only nullary Int functions are exported as checked_probe.
        let probe = unsafe { image.get::<unsafe extern "C" fn() -> i64>(b"checked_probe").unwrap() };
        result = Some(unsafe { probe() });
    });
    result.unwrap()
}

fn check_parameter(test: &str, module: &VbcModule, name: &str, entry: &str, expected: i64) {
    expect_refusal(test, name, UNPROVED_ENTRY, || {
        native_library::with_library(module, &[(name, "external_invoke")], |image| {
            // SAFETY: the unproved external entry accepts a machine-word carrier
            // and must reject it before inspecting any caller-owned memory.
            let invoke = unsafe {
                image.get::<unsafe extern "C" fn(usize) -> i64>(b"external_invoke").unwrap()
            };
            let _ = unsafe { invoke(1) };
        });
    });
    assert_eq!(native_result(module, entry), expected);
}

fn typed_call(body: &[Instruction]) -> usize {
    let mut sites = body.iter().enumerate().filter_map(|(pc, op)|
        matches!(op, Instruction::CallClosureTyped { .. }).then_some(pc));
    let pc = sites.next().expect("source issued a typed closure call");
    assert_eq!(sites.next(), None, "ambiguous call to mutate");
    pc
}

/// Only the protected call's recovery edge crosses these insertions.
/// Both the source and the mutated cache use instruction-relative offsets.
fn extend_protected_call(body: &mut [Instruction], extra: i32) -> usize {
    let call = typed_call(body);
    let [Instruction::NewClosure { .. }, Instruction::Mov { .. }, Instruction::TryBegin { handler_offset }]
        = &mut body[..call] else { panic!("unexpected protected-call prelude") };
    let target = call - 1 + usize::try_from(*handler_offset).unwrap();
    *handler_offset += extra;
    assert!(target > call && matches!(&body[target..],
        [Instruction::DropTyped { .. }, Instruction::RethrowException, ..]));
    call
}

fn erase_call_signature(body: &mut [Instruction]) -> usize {
    let call = typed_call(body);
    let Instruction::CallClosureTyped { dst, closure, args, .. } = body[call] else { unreachable!() };
    body[call] = Instruction::CallClosure { dst, closure, args };
    call
}

fn overwritten_callable() -> VbcModule {
    let mut module = compile(
        "fn known()->Int {73} fn probe()->Int {let callback:fn()->Int=known; callback()}",
    );
    let entry = module.find_function_by_name("probe").unwrap();
    let function = module.get_function_mut(entry).unwrap();
    let body = function.instructions.as_mut().unwrap();
    let call = extend_protected_call(body, 1);
    let Instruction::CallClosureTyped { closure, .. } = body[call] else { unreachable!() };
    body.insert(call, Instruction::LoadUnit { dst: closure });
    module
}

#[test]
fn a_known_callable_producer_does_not_authorize_an_overwritten_register() {
    expect_refusal("a_known_callable_producer_does_not_authorize_an_overwritten_register",
        "overwritten", INVALID_FORMATION, || {
            native_result(&overwritten_callable(), "probe");
        });
}

#[test]
fn an_erased_call_in_an_owned_body_requires_proof_before_emission() {
    let mut module = overwritten_callable();
    let id = module.find_function_by_name("probe").unwrap();
    let body = module.get_function_mut(id).unwrap().instructions.as_mut().unwrap();
    let pc = erase_call_signature(body);
    let Instruction::CallClosure { closure, .. } = body[pc] else { unreachable!() };
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context, LoweringConfig::debug("erased_callback").with_debug_info(false),
    );
    let error = lower.lower_module(&module).unwrap_err();
    assert!(error.to_string().contains(&format!(
        "{UNPROVED_ENTRY}: probe at VBC instruction {pc} (CallClosure, r{})", closure.0
    )), "{error}");
}

#[test]
fn a_null_legacy_closure_refuses_before_reading_its_environment() {
    expect_refusal("a_null_legacy_closure_refuses_before_reading_its_environment",
        "legacy", "native closure call received a null carrier", || {
            let mut module = overwritten_callable();
            let id = module.find_function_by_name("probe").unwrap();
            erase_call_signature(module.get_function_mut(id).unwrap().instructions.as_mut().unwrap());
            for function in &mut module.functions {
                function.owned_value_parameters = false;
                function.value_uses = None;
            }
            native_result(&module, "probe");
        });
}

#[test]
fn callable_parameters_require_their_own_producer_proof() {
    let module = compile(
        "fn invoke(callback:fn()->Int)->Int {callback()} fn known()->Int {73} fn main()->Int {invoke(known)}");
    check_parameter("callable_parameters_require_their_own_producer_proof", &module, "invoke", "main", 73);
}

#[test]
fn an_owned_callback_keeps_its_producer_at_a_private_call_entry() {
    let module = compile(r#"
        fn invoke(callback:fn()->Int)->Int {callback()}
        fn probe()->Int {
            let first = invoke(|| 19);
            let second = invoke(|| 73);
            first * 100 + second
        }
    "#);
    check_parameter("an_owned_callback_keeps_its_producer_at_a_private_call_entry", &module, "invoke", "probe", 1973);
}

#[test]
fn nested_callbacks_retain_their_selected_capture_until_the_last_owner() {
    let module = compile(r#"
        fn apply(callback:fn(Int)->Int, value:Int)->Int { callback(value) }
        fn forward(original:fn(Int)->Int, value:Int)->Int {
            apply(|item| original(item), value)
        }
        fn probe()->Int { forward(|item| item + 7, 66) }
    "#);
    native_library::with_library(&module, &[("probe", "nested_callback")], |image| {
        // SAFETY: the exported adapter has the source probe's nullary Int ABI.
        let probe = unsafe { image.get::<unsafe extern "C" fn() -> i64>(b"nested_callback").unwrap() };
        assert_eq!(unsafe { probe() }, 73);
    });
}

#[test]
fn a_capture_telescope_preserves_two_distinct_callbacks_and_a_scalar() {
    let module = compile(r#"
        fn apply(callback:fn(Int)->Int, value:Int)->Int { callback(value) }
        fn compose(first:fn(Int)->Int, second:fn(Int)->Int, extra:Int)->Int {
            apply(|item| first(second(item)) + extra, 6)
        }
        fn probe()->Int { compose(|item| item + 1, |item| item * 10, 12) }
    "#);
    native_library::with_library(&module, &[("probe", "capture_telescope")], |image| {
        // SAFETY: the generated source probe has the nullary native Int ABI.
        let probe = unsafe { image.get::<unsafe extern "C" fn() -> i64>(b"capture_telescope").unwrap() };
        assert_eq!(unsafe { probe() }, 73);
    });
}

#[test]
fn moving_a_callback_cannot_keep_a_consumed_owner_alive() {
    expect_refusal("moving_a_callback_cannot_keep_a_consumed_owner_alive",
        "consumed", INVALID_FORMATION, || {
            let mut module = compile("fn probe()->Int { let callback = || 73; callback() }");
            let probe = module.find_function_by_name("probe").unwrap();
            let function = module.get_function_mut(probe).unwrap();
            let alias = verum_vbc::Reg(function.register_count);
            function.register_count += 1;
            let body = function.instructions.as_mut().unwrap();
            let call = extend_protected_call(body, 2);
            let Instruction::CallClosureTyped { closure, type_ref, .. } = &mut body[call] else { unreachable!() };
            let original = std::mem::replace(closure, alias);
            let type_ref = type_ref.clone();
            body.insert(call, Instruction::Mov { dst: alias, src: original });
            body.insert(call + 1, Instruction::DropTyped { src: original, type_ref });
            native_result(&module, "probe");
        });
}

const JOINED: &str = r#"
    fn known()->Int {73}
    fn other()->Int {19}
    fn wrong()->Bool {true}
    fn choose(flag:Bool)->Int {
        let mut callback:fn()->Int = known;
        if flag {callback = other;}
        callback()
    }
    fn after_loop(turns:Int)->Int {
        let mut callback:fn()->Int = other;
        let mut i = 0;
        while i < turns {callback = known; i += 1;}
        callback()
    }
    fn alternate()->Int {choose(true)}
    fn probe()->Int {choose(false) * 1000000 + choose(true) * 10000 + after_loop(0) * 100 + after_loop(2)}
"#;

#[test]
fn joined_callables_execute_the_producer_on_the_taken_edge() {
    let module = compile(JOINED);
    let entry = module.find_function_by_name("probe").unwrap();
    let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.clone().into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73191973));
    native_library::with_library(&module, &[("probe", "joined_probe")], |library| {
        // SAFETY: the probe has no parameters and returns one native Int.
        let probe = unsafe { library.get::<unsafe extern "C" fn() -> i64>(b"joined_probe").unwrap() };
        assert_eq!(unsafe { probe() }, 73191973);
    });
}

#[test]
fn a_join_rejects_an_unknown_or_incompatible_alternative() {
    for incompatible in [false, true] {
        let mut module = compile(JOINED);
        let alternate = module.find_function_by_name("other").unwrap();
        let wrong = module.find_function_by_name("wrong").unwrap();
        let choose = module.find_function_by_name("choose").unwrap();
        let body = module.get_function_mut(choose).unwrap().instructions.as_mut().unwrap();
        let mut replaced = 0;
        for op in body {
            if let verum_vbc::Instruction::NewClosure { func_id, dst, .. } = op
                && *func_id == alternate.0
            {
                if incompatible { *func_id = wrong.0; }
                else { *op = verum_vbc::Instruction::LoadUnit { dst: *dst }; }
                replaced += 1;
            }
        }
        assert_eq!(replaced, 1, "the alternate producer was present on its branch");
        let case = if incompatible { "incompatible" } else { "unknown" };
        expect_refusal("a_join_rejects_an_unknown_or_incompatible_alternative",
            case, INVALID_FORMATION, || {
                // Enter the altered edge directly, before any unrelated call.
                native_result(&module, "alternate");
            });
    }
}

#[test]
fn a_selected_callable_cannot_acquire_a_different_body_convention() {
    let mut module = compile(
        "fn known()->Int {73} fn main()->Int {let callback:fn()->Int=known; callback()}",
    );
    let selected = module.find_function_by_name("known").unwrap();
    let descriptor = module.functions.iter_mut().find(|function| function.id == selected).unwrap();
    descriptor.owned_value_parameters = false;
    descriptor.value_uses = None;
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context, LoweringConfig::debug("mixed_callable").with_debug_info(false),
    );
    let error = lowering.lower_module(&module).unwrap_err();
    assert!(error.to_string().contains("incompatible owned parameter"), "{error}");
}

#[test]
fn a_selected_callable_keeps_its_declared_argument_count() {
    let mut module = compile(
        "fn known(value:Int)->Int {value} fn main()->Int {let callback:fn(Int)->Int=known; callback(73)}",
    );
    let entry = module.find_function_by_name("main").unwrap();
    let body = module.get_function_mut(entry).unwrap().instructions.as_mut().unwrap();
    let pc = typed_call(body);
    let Instruction::CallClosureTyped { args, closure, .. } = &mut body[pc] else { unreachable!() };
    assert_eq!(args.count, 1);
    args.count = 0;
    let reg = closure.0;
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context, LoweringConfig::debug("callable_arity").with_debug_info(false),
    );
    let error = lowering.lower_module(&module).unwrap_err();
    assert!(error.to_string().contains(&format!(
        "main at VBC instruction {pc} (CallClosureTyped, r{reg}, producer known): typed closure call requires its closed parameter contract"
    )), "{error}");

    // Removing the typed contract must not erase the selected producer's own arity.
    let body = module.get_function_mut(entry).unwrap().instructions.as_mut().unwrap();
    assert_eq!(erase_call_signature(body), pc);
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context, LoweringConfig::debug("legacy_arity").with_debug_info(false),
    );
    let error = lowering.lower_module(&module).unwrap_err();
    assert!(error.to_string().contains("argument count differs from its selected producer"), "{error}");
}

#[test]
fn an_erased_callable_signature_cannot_authorize_a_native_copy() {
    let module = compile("fn duplicate(selected:fn()->Int)->Int {let copied=selected;copied()} fn known()->Int {73} fn main()->Int {duplicate(known)}");
    let id = module.find_function_by_name("duplicate").unwrap();
    let body = module.get_function(id).unwrap().instructions.as_ref().unwrap();
    assert!(body.iter().any(|op| matches!(op, Instruction::CloneTyped {
        type_ref: verum_vbc::TypeRef::Function { .. }, ..
    })), "source must actually copy the callback");
    check_parameter("an_erased_callable_signature_cannot_authorize_a_native_copy", &module, "duplicate", "main", 73);
}

#[test]
fn native_callable_copy_checks_the_producers_semantic_signature() {
    let mut module = compile("fn known()->Int {73} fn main()->Int {let selected:fn()->Int=known;let copied=selected;copied()}");
    let mut changed = false;
    for function in &mut module.functions {
        for instruction in function.instructions.iter_mut().flatten() {
            if let verum_vbc::Instruction::CloneTyped { type_ref: verum_vbc::TypeRef::Function { return_type, .. }, .. } = instruction {
                **return_type = verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::BOOL);
                changed = true;
            }
        }
    }
    assert!(changed, "actual source callable copy");
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context, LoweringConfig::debug("mismatched_callable_copy").with_debug_info(false),
    );
    let error = lowering.lower_module(&module).unwrap_err();
    assert!(error.to_string().contains("copy producer does not match the declared signature"), "{error}");
}
