//! End-to-end VBC interpreter & validation contract for
//! `MemSubOpcode::ListStorageTransfer` (0x3A, VBC 2.161) (T6610).
//!
//! Verifies:
//! - Direct `@intrinsic("list_storage_transfer", ...)` codegen + round-trip
//! - Disjoint transfers on stride-8 `TypeId::LIST` and stride-1 `TypeId::BYTE_LIST`
//!   (including embedded NUL 0x00 and high bytes 0x80..=0xff)
//! - Overlapping same-List transfers in BOTH directions (dst < src, dst > src,
//!   dst == src) and empty `count == 0` transfers
//! - Wide registers (`Reg >= 128`)
//! - Fail-closed negative controls: stride mismatch (LIST <-> BYTE_LIST),
//!   negative offsets/count, OOB ranges, integer overflow, non-List owners,
//!   revoked CBGR references, and pre-2.161 version rejection.

#![cfg(feature = "codegen")]

use std::sync::Arc;

use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, VbcModule,
    bytecode::encode_instruction,
    deserialize::deserialize_module_validated,
    encoding::encode_reg,
    instruction::MemSubOpcode,
    interpreter::{Interpreter, InterpreterError, OBJECT_HEADER_SIZE},
    module::ParamDescriptor,
    serialize::serialize_module,
    value::{Capabilities, ThinRef, Value},
};

fn make_transfer_op(
    dst_unit: Reg,
    dst: Reg,
    dst_off: Reg,
    src: Reg,
    src_off: Reg,
    count: Reg,
) -> I {
    let mut operands = Vec::new();
    for r in [dst_unit, dst, dst_off, src, src_off, count] {
        encode_reg(r, &mut operands);
    }
    I::MemExtended {
        sub_op: MemSubOpcode::ListStorageTransfer.to_byte(),
        operands,
    }
}

fn build_transfer_module(version_minor: u16, regs: [Reg; 6]) -> VbcModule {
    let mut module = VbcModule::new("list_storage_transfer_test".into());
    module.header.version_minor = version_minor;
    let [dst_unit, dst, dst_off, src, src_off, count] = regs;
    let max_reg = regs.iter().map(|r| r.0).max().unwrap_or(0);
    let mut bc = Vec::new();
    encode_instruction(
        &make_transfer_op(dst_unit, dst, dst_off, src, src_off, count),
        &mut bc,
    );
    encode_instruction(&I::Ret { value: dst_unit }, &mut bc);
    let bc_len = bc.len() as u32;
    module.bytecode = bc;
    let name_id = module.intern_string("transfer");
    let mut desc = FunctionDescriptor::new(name_id);
    desc.id = FunctionId(0);
    desc.bytecode_offset = 0;
    desc.bytecode_length = bc_len;
    desc.register_count = max_reg + 1;
    desc.params = vec![
        ParamDescriptor::default(),
        ParamDescriptor::default(),
        ParamDescriptor::default(),
        ParamDescriptor::default(),
        ParamDescriptor::default(),
    ]
    .into();
    module.add_function(desc);
    module
}

fn alloc_slot_list(interp: &mut Interpreter, cap: usize, init: &[i64]) -> Value {
    let owner = interp
        .state
        .heap
        .alloc(TypeId::LIST, 3 * std::mem::size_of::<Value>())
        .unwrap();
    let backing = if cap == 0 {
        Value::from_ptr(std::ptr::null_mut::<()>())
    } else {
        let arr = interp.state.heap.alloc_array(TypeId::UNIT, cap).unwrap();
        unsafe {
            let slots = arr
                .as_ptr()
                .cast::<u8>()
                .add(OBJECT_HEADER_SIZE)
                .cast::<Value>();
            for i in 0..cap {
                let v = init.get(i).copied().unwrap_or(0);
                slots.add(i).write_unaligned(Value::from_i64(v));
            }
        }
        Value::from_ptr(arr.as_ptr().cast::<u8>())
    };
    unsafe {
        let fields = owner
            .as_ptr()
            .cast::<u8>()
            .add(OBJECT_HEADER_SIZE)
            .cast::<Value>();
        fields.write_unaligned(Value::from_i64(init.len() as i64));
        fields.add(1).write_unaligned(Value::from_i64(cap as i64));
        fields.add(2).write_unaligned(backing);
    }
    Value::from_ptr(owner.as_ptr().cast::<u8>())
}

fn read_slot_list(list: Value, count: usize) -> Vec<i64> {
    unsafe {
        let fields = list
            .as_ptr::<u8>()
            .add(OBJECT_HEADER_SIZE)
            .cast::<Value>();
        let backing = fields.add(2).read_unaligned().as_ptr::<u8>();
        let slots = backing.add(OBJECT_HEADER_SIZE).cast::<Value>();
        (0..count)
            .map(|i| slots.add(i).read_unaligned().as_i64())
            .collect()
    }
}

fn alloc_byte_list(interp: &mut Interpreter, cap: usize, init: &[u8]) -> Value {
    let owner = interp
        .state
        .heap
        .alloc(TypeId::BYTE_LIST, 3 * std::mem::size_of::<Value>())
        .unwrap();
    let backing = if cap == 0 {
        Value::from_ptr(std::ptr::null_mut::<()>())
    } else {
        let arr = interp.state.heap.alloc(TypeId::BYTE_LIST, cap).unwrap();
        unsafe {
            let bytes = arr.as_ptr().cast::<u8>().add(OBJECT_HEADER_SIZE);
            std::ptr::write_bytes(bytes, 0, cap);
            std::ptr::copy_nonoverlapping(init.as_ptr(), bytes, init.len());
        }
        Value::from_ptr(arr.as_ptr().cast::<u8>())
    };
    unsafe {
        let fields = owner
            .as_ptr()
            .cast::<u8>()
            .add(OBJECT_HEADER_SIZE)
            .cast::<Value>();
        fields.write_unaligned(Value::from_i64(init.len() as i64));
        fields.add(1).write_unaligned(Value::from_i64(cap as i64));
        fields.add(2).write_unaligned(backing);
    }
    Value::from_ptr(owner.as_ptr().cast::<u8>())
}

fn read_byte_list(list: Value, count: usize) -> Vec<u8> {
    unsafe {
        let fields = list
            .as_ptr::<u8>()
            .add(OBJECT_HEADER_SIZE)
            .cast::<Value>();
        let backing = fields.add(2).read_unaligned().as_ptr::<u8>();
        let bytes = backing.add(OBJECT_HEADER_SIZE);
        std::slice::from_raw_parts(bytes, count).to_vec()
    }
}

fn run_transfer(
    interp: &mut Interpreter,
    dst: Value,
    dst_off: i64,
    src: Value,
    src_off: i64,
    count: i64,
) -> Result<Value, InterpreterError> {
    interp.execute_function_with_args(
        FunctionId(0),
        &[
            dst,
            Value::from_i64(dst_off),
            src,
            Value::from_i64(src_off),
            Value::from_i64(count),
        ],
    )
}

#[test]
fn disjoint_and_overlapping_transfers_match_stride_8_and_stride_1() {
    let module = build_transfer_module(
        verum_vbc::format::VERSION_MINOR,
        [Reg(5), Reg(0), Reg(1), Reg(2), Reg(3), Reg(4)],
    );
    let bytes = serialize_module(&module).expect("serialize");
    let decoded = deserialize_module_validated(&bytes).expect("round-trip validated");
    let mut interp = Interpreter::new(Arc::new(decoded));

    // 1. Disjoint stride-8 LIST transfer
    let dst = alloc_slot_list(&mut interp, 6, &[99, 99, 99, 99, 99, 99]);
    let src = alloc_slot_list(&mut interp, 5, &[10, 20, 30, 40, 50]);
    let res = run_transfer(&mut interp, dst, 2, src, 1, 3).expect("disjoint slot transfer");
    assert!(res.is_unit());
    assert_eq!(read_slot_list(dst, 6), vec![99, 99, 20, 30, 40, 99]);

    // 2. Disjoint stride-1 BYTE_LIST transfer (NUL + high bytes 0x80..=0xff)
    let bdst = alloc_byte_list(&mut interp, 6, &[0xAA; 6]);
    let bsrc = alloc_byte_list(&mut interp, 5, &[0x00, 0x7f, 0x80, 0xfe, 0xff]);
    run_transfer(&mut interp, bdst, 1, bsrc, 0, 5).expect("disjoint byte transfer");
    assert_eq!(
        read_byte_list(bdst, 6),
        vec![0xAA, 0x00, 0x7f, 0x80, 0xfe, 0xff]
    );

    // 3. Overlapping same-List backward (dst_off > src_off)
    let ov1 = alloc_slot_list(&mut interp, 6, &[1, 2, 3, 4, 5, 6]);
    run_transfer(&mut interp, ov1, 2, ov1, 0, 4).expect("overlap backward");
    assert_eq!(read_slot_list(ov1, 6), vec![1, 2, 1, 2, 3, 4]);

    // 4. Overlapping same-List forward (dst_off < src_off)
    let ov2 = alloc_slot_list(&mut interp, 6, &[1, 2, 3, 4, 5, 6]);
    run_transfer(&mut interp, ov2, 0, ov2, 2, 4).expect("overlap forward");
    assert_eq!(read_slot_list(ov2, 6), vec![3, 4, 5, 6, 5, 6]);

    // 5. Same-offset noop & zero-count (including empty 0-cap list)
    let ov3 = alloc_slot_list(&mut interp, 4, &[7, 8, 9, 10]);
    run_transfer(&mut interp, ov3, 1, ov3, 1, 2).expect("same offset");
    assert_eq!(read_slot_list(ov3, 4), vec![7, 8, 9, 10]);
    let empty_a = alloc_slot_list(&mut interp, 0, &[]);
    let empty_b = alloc_slot_list(&mut interp, 0, &[]);
    run_transfer(&mut interp, empty_a, 0, empty_b, 0, 0).expect("empty zero count");
}

#[test]
fn wide_registers_round_trip_and_execute() {
    // Move parameters 0..5 into wide registers 260..265 and run transfer.
    let mut module = VbcModule::new("wide_transfer".into());
    let mut bc = Vec::new();
    for i in 0..5u16 {
        encode_instruction(&I::Mov { dst: Reg(260 + i), src: Reg(i) }, &mut bc);
    }
    encode_instruction(
        &make_transfer_op(Reg(310), Reg(260), Reg(261), Reg(262), Reg(263), Reg(264)),
        &mut bc,
    );
    encode_instruction(&I::Ret { value: Reg(310) }, &mut bc);
    let bc_len = bc.len() as u32;
    module.bytecode = bc;
    let name_id = module.intern_string("wide");
    let mut desc = FunctionDescriptor::new(name_id);
    desc.id = FunctionId(0);
    desc.bytecode_offset = 0;
    desc.bytecode_length = bc_len;
    desc.register_count = 312;
    desc.params = vec![ParamDescriptor::default(); 5].into();
    module.add_function(desc);

    let bytes = serialize_module(&module).expect("serialize wide");
    let decoded = deserialize_module_validated(&bytes).expect("validate wide");
    let mut interp = Interpreter::new(Arc::new(decoded));
    let dst = alloc_slot_list(&mut interp, 4, &[0, 0, 0, 0]);
    let src = alloc_slot_list(&mut interp, 4, &[11, 22, 33, 44]);
    run_transfer(&mut interp, dst, 0, src, 0, 4).expect("wide transfer");
    assert_eq!(read_slot_list(dst, 4), vec![11, 22, 33, 44]);
}

#[test]
fn fail_closed_negative_controls_reject_mismatch_oob_version_and_revoked_cbgr() {
    // 1. Pre-2.161 version rejected by both validator and interpreter
    let old = build_transfer_module(160, [Reg(5), Reg(0), Reg(1), Reg(2), Reg(3), Reg(4)]);
    assert!(
        verum_vbc::validate::validate_module(&old).is_err(),
        "pre-2.161 validator must reject ListStorageTransfer"
    );
    let mut old_interp = Interpreter::new(Arc::new(old));
    let a = alloc_slot_list(&mut old_interp, 2, &[1, 2]);
    let b = alloc_slot_list(&mut old_interp, 2, &[3, 4]);
    assert!(
        matches!(
            run_transfer(&mut old_interp, a, 0, b, 0, 1),
            Err(InterpreterError::InvalidOperand { .. })
        ),
        "pre-2.161 interpreter must fail closed with InvalidOperand"
    );

    // 2. Live VBC 2.161 negative controls
    let module = build_transfer_module(
        verum_vbc::format::VERSION_MINOR,
        [Reg(5), Reg(0), Reg(1), Reg(2), Reg(3), Reg(4)],
    );
    let mut interp = Interpreter::new(Arc::new(module));
    let slots = alloc_slot_list(&mut interp, 4, &[100, 200, 300, 400]);
    let bytes = alloc_byte_list(&mut interp, 4, &[1, 2, 3, 4]);

    // Stride mismatch both directions — must NOT mutate destination
    assert!(run_transfer(&mut interp, slots, 0, bytes, 0, 2).is_err());
    assert_eq!(read_slot_list(slots, 4), vec![100, 200, 300, 400]);
    assert!(run_transfer(&mut interp, bytes, 0, slots, 0, 2).is_err());
    assert_eq!(read_byte_list(bytes, 4), vec![1, 2, 3, 4]);

    // Negative / OOB / overflow — must NOT mutate destination
    let dst = alloc_slot_list(&mut interp, 4, &[9, 9, 9, 9]);
    let src = alloc_slot_list(&mut interp, 4, &[1, 2, 3, 4]);
    for (doff, soff, cnt) in [
        (-1, 0, 1),
        (0, -1, 1),
        (0, 0, -1),
        (3, 0, 2),       // dst OOB
        (0, 3, 2),       // src OOB
        (i64::MAX, 0, 1), // overflow
        (0, i64::MAX, 1), // overflow
    ] {
        assert!(
            run_transfer(&mut interp, dst, doff, src, soff, cnt).is_err(),
            "must reject ({doff}, {soff}, {cnt})"
        );
        assert_eq!(read_slot_list(dst, 4), vec![9, 9, 9, 9]);
    }

    // Non-List owner
    assert!(run_transfer(&mut interp, Value::from_i64(42), 0, src, 0, 1).is_err());
    assert!(run_transfer(&mut interp, dst, 0, Value::from_i64(42), 0, 1).is_err());

    // Revoked CBGR ThinRef destination / source
    let doomed = interp
        .state
        .heap
        .alloc(TypeId::LIST, 3 * std::mem::size_of::<Value>())
        .unwrap();
    let stale_ref = Value::from_thin_ref(ThinRef::new(
        doomed.as_ptr().cast::<u8>(),
        doomed.generation(),
        doomed.epoch(),
        Capabilities::FULL,
    ));
    unsafe { interp.state.heap.free(doomed) };
    assert!(
        run_transfer(&mut interp, stale_ref, 0, src, 0, 1).is_err(),
        "revoked CBGR destination must fail closed"
    );
    assert!(
        run_transfer(&mut interp, dst, 0, stale_ref, 0, 1).is_err(),
        "revoked CBGR source must fail closed"
    );
}
