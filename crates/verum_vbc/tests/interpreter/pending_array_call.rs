//! Exercise the graph call itself with a real pending return. The ordinary
//! handler can also execute a scalar plan, so matching its output alone
//! would not establish that the graph was able to continue.

use super::*;
use crate::{
    FunctionDescriptor, FunctionId, Instruction as I, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::BinaryFloatOp,
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterImage,
        dispatch_table::{DISPATCH_TABLE, DispatchResult, validate_frame_parameter_convention},
    },
    module::{Constant, ParamDescriptor},
    serialize::serialize_module,
    value::Capabilities,
};

const PARENT: FunctionId = FunctionId(0);
const MAKE: FunctionId = FunctionId(1);
const DOUBLE: FunctionId = FunctionId(2);
const ROOT: Reg = Reg(0);
const LOCAL: Reg = Reg(1);
const INDEX: Reg = Reg(2);
const LANE: Reg = Reg(3);

fn image() -> (Interpreter, Site) {
    let mut m = VbcModule::new("pending".into());
    let float = TypeRef::Concrete(TypeId::FLOAT);
    let array = TypeRef::Array {
        element: Box::new(float.clone()),
        length: 1,
    };
    let initial = m.add_constant(Constant::Float(2.0));
    let mut parent = FunctionDescriptor::new(m.intern_string("parent"));
    parent.id = PARENT;
    parent.register_count = 4;
    parent.return_type = float.clone();
    parent.bytecode_length = encode_instructions_with_fixup(
        &[
            I::Call {
                dst: ROOT,
                func_id: MAKE.0,
                args: RegRange::default(),
            },
            I::Mov {
                dst: LOCAL,
                src: ROOT,
            },
            I::LoadI {
                dst: INDEX,
                value: 0,
            },
            I::GetE {
                arr: LOCAL,
                idx: INDEX,
                dst: LANE,
            },
            I::DropTyped {
                src: LOCAL,
                type_ref: array.clone(),
            },
            I::Ret { value: LANE },
        ],
        &mut m.bytecode,
    ) as u32;
    m.add_function(parent);
    let mut make = FunctionDescriptor::new(m.intern_string("make"));
    make.id = MAKE;
    make.register_count = 5;
    make.return_type = array;
    make.bytecode_offset = m.bytecode.len() as u32;
    let start = m.bytecode.len();
    let args = RegRange::new(LANE, 1);
    encode_instructions_with_fixup(
        &[
            I::NewList {
                dst: ROOT,
                capacity_hint: 1,
            },
            I::LoadK {
                dst: LANE,
                const_id: initial.0,
            },
            I::ListPush {
                list: ROOT,
                val: LANE,
            },
            I::Mov {
                dst: LOCAL,
                src: ROOT,
            },
            I::LoadI {
                dst: INDEX,
                value: 0,
            },
            I::GetE {
                arr: LOCAL,
                idx: INDEX,
                dst: LANE,
            },
        ],
        &mut m.bytecode,
    );
    let call = m.bytecode.len() - start;
    encode_instructions_with_fixup(
        &[I::Call {
            dst: LANE,
            func_id: DOUBLE.0,
            args,
        }],
        &mut m.bytecode,
    );
    let site = Site::link(
        call,
        m.bytecode.len() - start,
        LANE,
        DOUBLE.0,
        args,
        5,
        ROOT,
    )
    .unwrap();
    encode_instructions_with_fixup(
        &[
            I::SetE {
                arr: LOCAL,
                idx: INDEX,
                value: LANE,
            },
            I::Mov {
                dst: Reg(4),
                src: LOCAL,
            },
            I::Ret { value: Reg(4) },
        ],
        &mut m.bytecode,
    );
    make.bytecode_length = (m.bytecode.len() - start) as u32;
    m.add_function(make);
    let mut double = FunctionDescriptor::new(m.intern_string("double"));
    double.id = DOUBLE;
    double.register_count = 2;
    double.return_type = float.clone();
    double.params.push(ParamDescriptor {
        name: m.intern_string("value"),
        type_ref: float.clone(),
        ..Default::default()
    });
    double.bytecode_offset = m.bytecode.len() as u32;
    double.bytecode_length = encode_instructions_with_fixup(
        &[
            I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(1),
                a: Reg(0),
                b: Reg(0),
            },
            I::DropTyped {
                src: Reg(0),
                type_ref: float,
            },
            I::Ret { value: Reg(1) },
        ],
        &mut m.bytecode,
    ) as u32;
    m.add_function(double);
    m.header.function_table_count = 3;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.state.config.count_instructions = false;
    (vm, site)
}

fn step(s: &mut InterpreterState) -> DispatchResult {
    validate_frame_parameter_convention(s).unwrap();
    let f = s
        .module
        .get_function(s.call_stack.current().unwrap().function)
        .unwrap();
    let byte = s.module.bytecode[(f.bytecode_offset + s.pc()) as usize];
    s.global_instruction_count += 1;
    s.set_pc(s.pc() + 1);
    DISPATCH_TABLE[usize::from(byte)](s).unwrap()
}

fn prepare(vm: &mut Interpreter, site: Site) {
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(PARENT, 4, 0, ROOT).unwrap();
    s.registers.push_frame(4);
    for _ in 0..7 {
        assert!(matches!(step(s), DispatchResult::Continue));
    }
    assert_eq!((s.call_stack.depth(), s.pc()), (2, site.pc()));
    assert_eq!(s.get_reg(LANE).try_as_f64(), Some(2.0));
    assert_eq!(s.get_reg(ROOT), s.get_reg(LOCAL));
}

fn warm() -> (Interpreter, Site) {
    let (mut vm, site) = image();
    for _ in 0..3 {
        assert_eq!(vm.execute_function(PARENT).unwrap().try_as_f64(), Some(4.));
    }
    (vm, site)
}

#[test]
fn scalar_edge_preserves_construction_until_both_array_lifetimes_end() {
    let (mut vm, site) = warm();
    for _ in 0..2 {
        let live = vm.state.heap.allocated();
        let before = vm.state.heap.stats().total_frees;
        prepare(&mut vm, site);
        let s = &mut vm.state;
        assert!(s.transient.local_lists.departing(2));
        let start = s.global_instruction_count;
        let owner = s.get_reg(ROOT);
        let stamp = s
            .registers
            .get_generation_epoch(s.reg_base() + u32::from(LOCAL.0));
        assert!(site.run(s));
        assert_eq!(
            (s.global_instruction_count - start, s.pc()),
            (4, site.resume)
        );
        assert_eq!(s.get_reg(LANE).try_as_f64(), Some(4.));
        assert_eq!(s.get_reg(LOCAL), owner);
        assert_eq!(
            s.registers
                .get_generation_epoch(s.reg_base() + u32::from(LOCAL.0)),
            stamp
        );
        assert!(s.transient.local_lists.departing(2));
        for _ in 0..3 {
            assert!(matches!(step(s), DispatchResult::Continue));
        }
        assert_eq!(s.call_stack.depth(), 1);
        assert!(s.transient.local_lists.departing(1));
        assert!(
            !s.transient
                .local_lists
                .permits_graph_call(s, site.args, LANE, true)
        );
        assert_eq!(s.heap.stats().total_frees, before);
        for _ in 0..4 {
            assert!(matches!(step(s), DispatchResult::Continue));
        }
        let DispatchResult::FinalReturn(value) = step(s) else {
            panic!("expected parent return")
        };
        assert_eq!(value.try_as_f64(), Some(4.));
        assert_eq!(s.heap.stats().total_frees - before, 2);
        assert_eq!(s.heap.allocated(), live);
        s.transient.leave(false);
    }
}

#[test]
fn stale_or_exposed_constructor_never_skips_the_ordinary_call() {
    for change in 0..7 {
        let (mut vm, site) = warm();
        prepare(&mut vm, site);
        let s = &mut vm.state;
        assert!(s.transient.local_lists.departing(2));
        assert!(
            s.transient
                .local_lists
                .permits_graph_call(s, site.args, LANE, true)
        );
        assert!(
            !s.transient
                .local_lists
                .permits_graph_call(s, site.args, LANE, false)
        );
        for alias in [ROOT, LOCAL] {
            assert!(
                !s.transient
                    .local_lists
                    .permits_graph_call(s, site.args, alias, true)
            );
            assert!(!s.transient.local_lists.permits_graph_call(
                s,
                RegRange::new(alias, 1),
                LANE,
                true
            ));
        }
        match change {
            0 | 1 => s.registers.bump_generation(s.reg_base() + change),
            2 => s.set_reg(LOCAL, Value::unit()),
            3 => {
                let owner = s.get_reg(ROOT).as_ptr::<u8>();
                let record = s
                    .heap
                    .get_object(owner.wrapping_add(crate::interpreter::OBJECT_HEADER_SIZE))
                    .unwrap();
                let bytes = record.data_slice();
                let backing =
                    Value::from_bits(u64::from_ne_bytes(bytes[16..24].try_into().unwrap()));
                s.heap
                    .project_slot(
                        owner.addr(),
                        2,
                        backing.as_ptr::<u8>().addr(),
                        0,
                        Capabilities::READ_ONLY,
                    )
                    .unwrap();
            }
            4 => s.config.max_instructions = s.global_instruction_count + 3,
            5 => {
                s.global_instruction_count = 254;
                s.config.cancel_flag = Some(std::sync::Arc::new(
                    std::sync::atomic::AtomicBool::new(false),
                ));
            }
            _ => s.set_reg(ROOT, Value::unit()),
        }
        let start = (
            s.pc(),
            s.global_instruction_count,
            s.heap.stats().total_frees,
        );
        assert!(!site.run(s), "change={change}");
        assert_eq!(
            (
                s.pc(),
                s.global_instruction_count,
                s.heap.stats().total_frees
            ),
            start
        );
        assert_eq!(s.get_reg(LANE).try_as_f64(), Some(2.));
    }
}
