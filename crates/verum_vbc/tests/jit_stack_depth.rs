//! T6894. The host entry consumes one VM frame. Direct native edges must
//! respect the remaining frame budget even when all callees are cached.
use std::sync::Arc;
use verum_vbc::{
    bytecode::encode_instruction,
    instruction::{Instruction as I, Reg, RegRange, UnaryIntOp},
    interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
    jit::{JitCache, JitPolicy, LiveFrameExits},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{TypeId, TypeRef},
};

const LEAF: u32 = 5;

// f5 returns 100. Each caller increments the result after its Call, so
// none of the edges can be replaced by a tail call.
fn chain() -> Arc<VbcModule> {
    let mut module = VbcModule::new("stack_depth".into());
    for i in 0..=LEAF {
        let mut f = FunctionDescriptor::new(module.intern_string(&format!("f{i}")));
        f.id = FunctionId(i);
        f.register_count = 1;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.bytecode_offset = module.bytecode.len() as u32;
        let mut emit = |op| encode_instruction(&op, &mut module.bytecode);
        if i == LEAF {
            emit(I::LoadI {
                dst: Reg(0),
                value: 100,
            });
        } else {
            emit(I::Call {
                dst: Reg(0),
                func_id: i + 1,
                args: RegRange::new(Reg(0), 0),
            });
            emit(I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(0),
                src: Reg(0),
            });
        }
        emit(I::Ret { value: Reg(0) });
        f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
        module.add_function(f);
    }
    module.header.function_table_count = LEAF + 1;
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    Arc::new(module)
}

fn machine(policy: JitPolicy, limit: usize) -> Interpreter {
    InterpreterImage::from_linked(chain())
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: policy,
            max_stack_depth: limit,
            // Metering already separates child frames, masking the direct edge.
            max_instructions: 0,
            timeout_ms: 0,
            cancel_flag: None,
            count_instructions: false,
            ..Default::default()
        })
        .unwrap()
}

fn exits(vm: &Interpreter) -> LiveFrameExits {
    vm.state
        .baseline_jit()
        .map(JitCache::live_frame_exits)
        .unwrap_or_default()
}

fn overflow(vm: &mut Interpreter, root: u32, limit: usize) {
    let before = exits(vm);
    let error = vm.execute_function(FunctionId(root)).unwrap_err();
    match error {
        InterpreterError::StackOverflow { depth, max_depth } => {
            assert_eq!((depth, max_depth), (limit, limit), "f{root}");
        }
        other => panic!("f{root}, limit {limit}: {other:?}"),
    }
    assert_eq!(exits(vm).returned, before.returned);
}

fn exact_fit(vm: &mut Interpreter, root: u32, policy: JitPolicy) {
    let before = exits(vm);
    let value = vm.execute_function(FunctionId(root)).unwrap();
    assert_eq!(value.try_as_i64(), Some(100 + i64::from(LEAF - root)));
    let native = cfg!(all(
        target_arch = "aarch64",
        any(target_os = "linux", target_os = "macos")
    )) && policy == JitPolicy::AllowNative;
    let after = exits(vm);
    assert_eq!(
        after.returned,
        before.returned + u64::from(native),
        "f{root}"
    );
    assert_eq!(after.deoptimized, before.deoptimized);
}

#[test]
fn live_calls_preserve_stack_overflow_on_cold_and_warm_frames() {
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        for limit in [1, 2, 4] {
            let root = LEAF - limit as u32;
            let mut vm = machine(policy, limit);
            overflow(&mut vm, root, limit);
            vm.reset();
            // The same suffix fits as a host entry, but not below its caller.
            exact_fit(&mut vm, root + 1, policy);
            overflow(&mut vm, root, limit);
        }
    }
}

#[test]
fn four_direct_edges_fit_five_live_frames() {
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = machine(policy, 5);
        exact_fit(&mut vm, 1, policy);
        exact_fit(&mut vm, 1, policy);
    }
}

#[cfg(all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos")))]
#[test]
fn bottom_up_compilation_cannot_hide_a_fifth_native_edge() {
    let module = chain();
    let mut cache = JitCache::new(&module, module.functions.len());
    for id in (1..=LEAF).rev() {
        let entry = cache.get_or_compile(&module, FunctionId(id)).unwrap();
        assert!(!entry.has_deopt_ops(), "f{id}");
    }
    assert!(cache.get_or_compile(&module, FunctionId(0)).is_none());
    assert!(cache.get_or_compile(&module, FunctionId(1)).is_some());
}
