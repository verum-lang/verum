//! T6788. Resolve through the production CFG and declaration identity checks.
use super::{FunctionContext, InstructionFlow, LoweringBody};
use std::{borrow::Cow, sync::Arc};
use verum_llvm::context::Context;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, VbcModule,
    instruction::RegRange, module::Constant,
};

fn call() -> I {
    I::CallR {
        dst: Reg(0),
        func: Reg(1),
        argc: 0,
    }
}

fn load() -> I {
    I::LoadK {
        dst: Reg(1),
        const_id: 0,
    }
}

fn check(ops: &[I], rewritten: &[usize], rejection: Option<&str>) {
    let mut source = VbcModule::new("borrow".into());
    let mut callee = FunctionDescriptor::new(source.intern_string("answer"));
    callee.id = FunctionId(0);
    callee.return_type = TypeRef::Concrete(TypeId::INT);
    callee.register_count = 1;
    callee.instructions = Some(
        [
            I::LoadI {
                dst: Reg(0),
                value: 42,
            },
            I::Ret { value: Reg(0) },
        ]
        .into_iter()
        .collect(),
    );
    let target = source.add_function(callee);
    assert_eq!(source.add_constant(Constant::Function(target)).0, 0);
    let mut caller = FunctionDescriptor::new(source.intern_string("probe"));
    caller.id = FunctionId(1);
    caller.register_count = 2;
    caller.return_type = TypeRef::Concrete(TypeId::INT);
    caller.instructions = Some(ops.iter().cloned().collect());
    let id = source.add_function(caller);
    let declaration = source.get_function(id).unwrap();
    let original = declaration.instructions.as_deref().unwrap();
    let mut body = LoweringBody::new(declaration, original);
    assert!(std::ptr::eq(body.descriptor, declaration));
    assert!(std::ptr::eq(body.instructions.as_ref(), original));

    let context = Context::create();
    let module = context.create_module("borrow");
    let ty = context.i64_type().fn_type(&[], false);
    let answer = module.add_function("answer", ty, None);
    let probe = module.add_function("probe", ty, None);
    let mut ctx = FunctionContext::with_vbc_module(&context, &module, &source, probe, "probe");
    ctx.set_func_id_map(Arc::new([(target.0, answer)].into_iter().collect()));
    ctx.set_vbc_function_id(id);
    let flow = InstructionFlow::build(&source, original).unwrap();
    let result = flow.resolve_bare_calls(&ctx, &mut body.instructions);
    if let Some(reason) = rejection {
        let error = result.unwrap_err().to_string();
        assert!(error.contains("CallR") && error.contains(reason), "{error}");
    } else {
        let targets = result.unwrap();
        assert_eq!(targets.len(), rewritten.len());
        for pc in rewritten {
            assert_eq!(targets.get(pc), Some(&target));
        }
    }
    assert_eq!(
        matches!(&body.instructions, Cow::Borrowed(_)),
        rewritten.is_empty()
    );
    assert_eq!(
        std::ptr::eq(body.instructions.as_ref(), original),
        rewritten.is_empty()
    );
    assert_eq!(declaration.instructions.as_deref(), Some(ops));
    for (pc, op) in body.instructions.iter().enumerate() {
        if rewritten.contains(&pc) {
            assert_eq!(
                *op,
                I::Call {
                    dst: Reg(0),
                    func_id: target.0,
                    args: RegRange::new(Reg(0), 0),
                }
            );
        } else {
            assert_eq!(op, &ops[pc]);
        }
    }
}

#[test]
fn borrowed_body_survives_plain_and_unreachable_calls() {
    let ret = || I::Ret { value: Reg(0) };
    check(
        &[
            I::LoadI {
                dst: Reg(0),
                value: 8,
            },
            ret(),
        ],
        &[],
        None,
    );
    check(
        &[
            I::LoadI {
                dst: Reg(0),
                value: 8,
            },
            ret(),
            call(),
        ],
        &[],
        None,
    );
}

#[test]
fn selected_bare_calls_share_one_private_body() {
    check(
        &[load(), call(), load(), call(), I::Ret { value: Reg(0) }],
        &[1, 3],
        None,
    );
}

#[test]
fn rejected_bare_call_never_rewrites_module_storage() {
    let refusal = Some("no unique bare function producer");
    check(&[call(), I::Ret { value: Reg(0) }], &[], refusal);
    check(
        &[load(), call(), call(), I::Ret { value: Reg(0) }],
        &[1],
        refusal,
    );
}
