//! A verified float graph would otherwise skip every dispatcher poll.
//! Both the scalar dispatcher and the graph must get a chance to sweep.
use verum_common::List;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryFloatOp, CompareOp, UnaryIntOp},
    interpreter::{InterpreterConfig, InterpreterImage},
    module::Constant,
    serialize::serialize_module,
};

fn run(counted: bool, threshold: usize) -> (usize, u64) {
    let mut m = VbcModule::new("gc_crossing".into());
    let mut f = FunctionDescriptor::new(m.intern_string("run"));
    f.id = FunctionId(0);
    f.register_count = 6;
    f.return_type = TypeRef::Concrete(TypeId::I64);
    m.add_constant(Constant::Float(0.25));
    // Three entry operations. Loop size 16. The 12-op float region
    // starts at instruction counts 8,24,...,248,264,... and ends with
    // the backedge. Every poll boundary lies inside one such region.
    let mut ir = List::new();
    ir.push(I::LoadI {
        dst: Reg(0),
        value: 0,
    });
    ir.push(I::LoadI {
        dst: Reg(1),
        value: 600,
    });
    ir.push(I::LoadK {
        dst: Reg(4),
        const_id: 0,
    });
    ir.push(I::CmpI {
        op: CompareOp::Lt,
        dst: Reg(3),
        a: Reg(0),
        b: Reg(1),
    });
    ir.push(I::JmpNot {
        cond: Reg(3),
        offset: 15,
    });
    ir.push(I::New {
        dst: Reg(2),
        type_id: TypeId::UNIT.0,
        field_count: 1,
    });
    ir.push(I::UnaryI {
        op: UnaryIntOp::Inc,
        dst: Reg(0),
        src: Reg(0),
    });
    for _ in 0..11 {
        ir.push(I::BinaryF {
            op: BinaryFloatOp::Add,
            dst: Reg(5),
            a: Reg(4),
            b: Reg(4),
        });
    }
    ir.push(I::Jmp { offset: -15 });
    ir.push(I::Ret { value: Reg(0) });
    encode_instructions_with_fixup(&ir, &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    let mut cfg = InterpreterConfig::default();
    cfg.timeout_ms = 0;
    cfg.max_instructions = 10000;
    cfg.count_instructions = counted;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(cfg)
        .unwrap();
    vm.state.set_safepoint_gc_threshold(threshold);
    assert_eq!(
        vm.execute_function(FunctionId(0)).unwrap().try_as_i64(),
        Some(600)
    );
    assert_eq!(vm.state.global_instruction_count, 9606);
    (
        vm.state.heap.object_count(),
        vm.state.heap.stats().collections,
    )
}

#[test]
fn periodic_collection_survives_float_loop_crossing_every_poll() {
    assert_eq!(run(false, 0), (600, 0));
    let reference = run(true, 64);
    assert_eq!(run(false, 64), reference);
    let (live, sweeps) = reference;
    assert!(sweeps > 0 && live < 150, "live={live} sweeps={sweeps}");
}
