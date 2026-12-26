//! The eager projection and the lazy compiler/LLVM path must agree even
//! when a later function introduces a lower id or shadows a named context.
use crate::bytecode::encode_instruction;
use crate::instruction::{Instruction as I, Reg};
use crate::interpreter::{Interpreter, InterpreterConfig, InterpreterImage};
use crate::module::{
    CTX_DYNAMIC_SLOT_BASE as BASE, CTX_SLOT_COUNT as END, FunctionDescriptor, FunctionId,
    VbcModule, XMOD_CALL_ID_BAND_BASE as BAND,
};
use crate::serialize::serialize_module;
use std::sync::Arc;

fn add_body(module: &mut VbcModule, body: &[I]) {
    let n = module.functions.len() as u32;
    let mut f = FunctionDescriptor::new(module.intern_string(&format!("probe{n}")));
    f.id = FunctionId(n);
    f.has_source_body = true;
    f.register_count = 1;
    f.bytecode_offset = module.bytecode.len() as u32;
    for instruction in body {
        encode_instruction(instruction, &mut module.bytecode);
    }
    encode_instruction(&I::RetV, &mut module.bytecode);
    f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
    module.add_function(f);
    module.header.function_table_count = n + 1;
}

fn get(ctx_type: u32) -> I {
    I::CtxGet {
        dst: Reg(0),
        ctx_type,
    }
}

fn admitted(module: &VbcModule) -> InterpreterImage {
    InterpreterImage::decode(&serialize_module(module).unwrap()).unwrap()
}

#[test]
fn strict_image_installs_lexical_then_named_slots_including_unused_bodies() {
    let mut m = VbcModule::new("projection".into());
    let a = m.intern_string("first").0;
    let b = m.intern_string("second").0;
    let c = m.intern_string("third").0;
    let d = m.intern_string("fourth").0;
    add_body(
        &mut m,
        &[
            I::PushContext {
                name: b,
                handler: Reg(0),
            },
            I::PopContext { name: b },
            I::PopContext { name: a },
            get(d),
        ],
    );
    add_body(
        &mut m,
        &[
            I::CtxCheckNegative {
                ctx_type: c,
                func_name: a,
            },
            I::CtxProvide {
                ctx_type: b,
                value: Reg(0),
                body_offset: 0,
            },
            get(d),
        ],
    );
    let eq = m.intern_string("core.base.primitives.eq");
    m.external_function_names.push((FunctionId(BAND), eq));
    let mut image = admitted(&m);
    image.prepare_dispatch();
    assert!(image.module().functions.len() > m.functions.len());
    let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
    let (_, installed) = vm.state.ctx_dense_slot_map.as_ref().expect("preinstalled");
    assert_eq!(installed, &vm.state.module.ctx_dense_slot_map());
    for (index, id) in [b, c, d, a].into_iter().enumerate() {
        assert_eq!(vm.state.ctx_dense_slot(id).unwrap(), BASE + index as u32);
    }
}

#[test]
fn empty_projection_stays_lazy_and_copy_on_write_cannot_reuse_it() {
    let mut m = VbcModule::new("edit".into());
    add_body(&mut m, &[]);
    let mut vm = admitted(&m)
        .instantiate(InterpreterConfig::default())
        .unwrap();
    assert!(vm.state.ctx_dense_slot_map.is_none());
    assert_eq!(vm.state.ctx_dense_slot(7).unwrap(), BASE);
    Arc::make_mut(&mut vm.state.module).functions[0].instructions = Some(vec![get(7), get(1)]);
    assert_eq!(vm.state.ctx_dense_slot(7).unwrap(), BASE + 1);
    let mut checked = Interpreter::try_new_validated(vm.state.module.clone()).unwrap();
    assert_eq!(
        checked.state.ctx_dense_slot_map.as_ref().unwrap().1.len(),
        2
    );
    assert_eq!(checked.state.ctx_dense_slot(1).unwrap(), BASE);
    checked.state.module = Arc::new(m);
    assert_eq!(checked.state.ctx_dense_slot(7).unwrap(), BASE);
}

#[test]
fn compaction_preserves_the_lowest_distinct_ids_and_overflow_never_aliases() {
    let mut m = VbcModule::new("capacity".into());
    // More than two full buffers, duplicates, lexical ids in reverse order
    // and a smaller named id. Overflow must never return the raw id 1.
    let mut body = verum_common::List::new();
    for id in (2..=1200).rev() {
        body.push(get(id));
        body.push(get(id));
    }
    body.push(I::PopContext { name: 1 });
    add_body(&mut m, &body);
    let slots = m.ctx_dense_slot_map();
    let mut vm = admitted(&m)
        .instantiate(InterpreterConfig::default())
        .unwrap();
    assert_eq!(vm.state.ctx_dense_slot_map.as_ref().unwrap().1, slots);
    for rank in 0..END - BASE {
        assert_eq!(vm.state.ctx_dense_slot(2 + rank).unwrap(), BASE + rank);
    }
    for id in [1, 2 + END - BASE, u32::MAX] {
        assert!(vm.state.ctx_dense_slot(id).is_err());
    }
}

#[test]
fn even_unused_scalar_and_context_operands_must_fit_the_declared_frame() {
    let bad = Reg(9);
    let add = |dst, a, b| I::BinaryI {
        op: crate::instruction::BinaryIntOp::Add,
        dst,
        a,
        b,
    };
    for op in [
        I::Mov {
            dst: bad,
            src: Reg(0),
        },
        I::Mov {
            dst: Reg(0),
            src: bad,
        },
        I::CvtIF {
            dst: Reg(0),
            src: bad,
        },
        I::Not {
            dst: bad,
            src: Reg(0),
        },
        add(bad, Reg(0), Reg(0)),
        add(Reg(0), bad, Reg(0)),
        add(Reg(0), Reg(0), bad),
        I::LoadSmallI { dst: bad, value: 1 },
        I::LoadI {
            dst: bad,
            value: 10_000,
        },
        I::LoadF {
            dst: bad,
            value: 1.5,
        },
        I::LoadTrue { dst: bad },
        I::LoadFalse { dst: bad },
        I::LoadUnit { dst: bad },
        I::LoadNil { dst: bad },
        I::CtxGet {
            dst: bad,
            ctx_type: 1,
        },
        I::CtxProvide {
            ctx_type: 1,
            value: bad,
            body_offset: 0,
        },
        I::PushContext {
            name: 1,
            handler: bad,
        },
    ] {
        let mut m = VbcModule::new("rejected".into());
        add_body(&mut m, &[]);
        add_body(&mut m, &[get(1), op.clone()]);
        let bytes = serialize_module(&m).unwrap();
        assert!(
            matches!(
                InterpreterImage::decode(&bytes),
                Err(crate::VbcError::RegisterOutOfBounds { reg: 9, max: 1, .. })
            ),
            "{op:?}"
        );
        assert!(
            matches!(
                crate::deserialize::deserialize_archive_member_validated(&bytes),
                Err(crate::VbcError::RegisterOutOfBounds { reg: 9, max: 1, .. })
            ),
            "{op:?}"
        );
        let mut structured = VbcModule::new("structured".into());
        add_body(&mut structured, &[]);
        structured.functions[0].instructions = Some(vec![op.clone()]);
        assert!(
            matches!(
                crate::validate::validate_module(&structured),
                Err(crate::VbcError::RegisterOutOfBounds { reg: 9, max: 1, .. })
            ),
            "{op:?}"
        );
        m.functions[1].instructions = Some(vec![get(1)]);
        assert!(
            Interpreter::try_new_validated(Arc::new(m)).is_err(),
            "{op:?}"
        );
    }
}
