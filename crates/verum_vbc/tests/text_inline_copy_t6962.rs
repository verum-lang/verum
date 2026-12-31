//! T6962 end-to-end VBC interpreter acceptance suite:
//! - single-allocation `TEXT_INLINE` typed clones across empty, UTF-8, embedded NUL,
//!   and spare-capacity inputs;
//! - in-place `AppendReserved` mutation & `Concat` isolation after clone;
//! - exception stack unwinding across cloned `TEXT_INLINE` locals;
//! - repeated VM execution without reset (flat live heap bytes & object count).

use std::sync::Arc;
use verum_vbc::bytecode::encode_instruction;
use verum_vbc::instruction::{Instruction, Reg, TextSubOpcode};
use verum_vbc::interpreter::{Interpreter, ObjectFlags, ObjectHeader};
use verum_vbc::module::{Constant, FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::types::{StringId, TypeId, TypeRef};
use verum_vbc::value::Value;

const OBJECT_HEADER_SIZE: usize = std::mem::size_of::<ObjectHeader>();
const TEXT_RECORD_SIZE: usize = 24;

fn build_module(
    register_count: u16,
    return_type: TypeRef,
    ops: &[Instruction],
) -> (Arc<VbcModule>, FunctionId) {
    let mut module = VbcModule::new("t6962".into());
    module.header.version_major = verum_vbc::format::VERSION_MAJOR;
    module.header.version_minor = verum_vbc::format::VERSION_MINOR;
    let mut desc = FunctionDescriptor::new(StringId::EMPTY);
    desc.id = FunctionId(0);
    desc.register_count = register_count;
    desc.return_type = return_type;
    for op in ops {
        encode_instruction(op, &mut module.bytecode);
    }
    desc.bytecode_length = module.bytecode.len() as u32;
    let id = module.add_function(desc);
    module.header.function_table_count = 1;
    (Arc::new(module), id)
}

fn read_text_fields(val: Value) -> (Value, i64, i64) {
    // SAFETY: caller passes a live managed TypeId::TEXT record.
    unsafe {
        let fields = val.as_ptr::<u8>().add(OBJECT_HEADER_SIZE).cast::<Value>();
        (*fields, (*fields.add(1)).as_i64(), (*fields.add(2)).as_i64())
    }
}

fn read_text_bytes(val: Value) -> Vec<u8> {
    if val.is_small_string() {
        return val.as_small_string().as_bytes().to_vec();
    }
    let (ptr_val, len, _) = read_text_fields(val);
    let len = len as usize;
    if len == 0 {
        return Vec::new();
    }
    let ptr = if ptr_val.is_regular_ptr() {
        ptr_val.as_ptr::<u8>()
    } else {
        ptr_val.as_i64() as *const u8
    };
    // SAFETY: live Text record with `len` initialized bytes.
    unsafe { std::slice::from_raw_parts(ptr, len).to_vec() }
}

fn read_trailing_nul(val: Value) -> u8 {
    let (ptr_val, len, _) = read_text_fields(val);
    let ptr = if ptr_val.is_regular_ptr() {
        ptr_val.as_ptr::<u8>()
    } else {
        ptr_val.as_i64() as *const u8
    };
    // SAFETY: non-empty cloned TEXT_INLINE reserves `len + 1` bytes.
    unsafe { *ptr.add(len as usize) }
}

fn drop_text_via_vm(vm: &mut Interpreter, val: Value) {
    let (drop_mod, drop_fn) = build_module(
        2,
        TypeRef::Concrete(TypeId::UNIT),
        &[
            Instruction::DropTyped {
                src: Reg(0),
                type_ref: TypeRef::Concrete(TypeId::TEXT),
            },
            Instruction::LoadUnit { dst: Reg(1) },
            Instruction::Ret { value: Reg(1) },
        ],
    );
    let saved = std::mem::replace(&mut vm.state.module, drop_mod);
    vm.execute_function_with_args(drop_fn, &[val]).unwrap();
    vm.state.module = saved;
}

fn clone_text_via_vm(vm: &mut Interpreter, val: Value) -> Value {
    let (clone_mod, clone_fn) = build_module(
        2,
        TypeRef::Concrete(TypeId::TEXT),
        &[
            Instruction::CloneTyped {
                dst: Reg(1),
                src: Reg(0),
                type_ref: TypeRef::Concrete(TypeId::TEXT),
            },
            Instruction::Ret { value: Reg(1) },
        ],
    );
    let saved = std::mem::replace(&mut vm.state.module, clone_mod);
    let out = vm.execute_function_with_args(clone_fn, &[val]).unwrap();
    vm.state.module = saved;
    out
}

#[test]
fn t6962_wire_clone_and_drop_across_empty_utf8_and_spare_capacity() {
    let (module, fn_id) = build_module(
        2,
        TypeRef::Concrete(TypeId::TEXT),
        &[
            Instruction::CloneTyped {
                dst: Reg(1),
                src: Reg(0),
                type_ref: TypeRef::Concrete(TypeId::TEXT),
            },
            Instruction::Ret { value: Reg(1) },
        ],
    );
    let mut vm = Interpreter::new(module);

    // SmallString stays immediate (0 allocs).
    let small = Value::from_small_string("abc").unwrap();
    let allocs0 = vm.state.heap.stats().total_allocs;
    assert_eq!(vm.execute_function_with_args(fn_id, &[small]).unwrap(), small);
    assert_eq!(vm.state.heap.stats().total_allocs, allocs0);

    // Empty heap Text with spare capacity -> single 24B TEXT_INLINE.
    let empty_src = vm.state.heap.alloc_text_with_capacity(b"", 1024).unwrap();
    let empty_val = Value::from_ptr(empty_src.as_ptr().cast::<u8>());
    let a0 = vm.state.heap.stats().total_allocs;
    let empty_copy = vm.execute_function_with_args(fn_id, &[empty_val]).unwrap();
    assert_eq!(vm.state.heap.stats().total_allocs - a0, 1);
    // SAFETY: live managed Text record.
    let hdr = unsafe { &*empty_copy.as_ptr::<ObjectHeader>() };
    assert!(hdr.flags.contains(ObjectFlags::TEXT_INLINE));
    assert_eq!(hdr.size as usize, TEXT_RECORD_SIZE);
    assert_eq!(read_text_fields(empty_copy).1, 0);
    assert_eq!(read_text_fields(empty_copy).2, 0);
    drop_text_via_vm(&mut vm, empty_copy);
    drop_text_via_vm(&mut vm, empty_val);

    // Long UTF-8 + embedded NUL with large spare capacity.
    let payload = "Привет\0λ-🚀/a/b/c/d/e/f/g/h/i/j/k/l/m/n/o/p/q/r/s/t/u/v/w/x/y/z".as_bytes();
    let src = vm.state.heap.alloc_text_with_capacity(payload, 8192).unwrap();
    let src_val = Value::from_ptr(src.as_ptr().cast::<u8>());
    let a1 = vm.state.heap.stats().total_allocs;
    let copy = vm.execute_function_with_args(fn_id, &[src_val]).unwrap();
    assert_eq!(vm.state.heap.stats().total_allocs - a1, 1);
    // SAFETY: live managed Text record.
    let hdr = unsafe { &*copy.as_ptr::<ObjectHeader>() };
    assert!(hdr.flags.contains(ObjectFlags::TEXT_INLINE));
    assert!(!hdr.flags.contains(ObjectFlags::TEXT_OWNED_BUFFER));
    assert_eq!(hdr.size as usize, TEXT_RECORD_SIZE + payload.len() + 1);
    let (_, len, cap) = read_text_fields(copy);
    assert_eq!(len as usize, payload.len());
    assert_eq!(cap as usize, payload.len());
    assert_eq!(read_text_bytes(copy), payload);
    assert_eq!(read_trailing_nul(copy), 0);
    assert_eq!(read_text_fields(src_val).2, 8192);

    drop_text_via_vm(&mut vm, copy);
    assert_eq!(read_text_bytes(src_val), payload);
    drop_text_via_vm(&mut vm, src_val);
    assert_eq!(vm.state.heap.allocated(), 0);
    assert_eq!(vm.state.heap.object_count(), 0);
}

#[test]
fn t6962_mutation_after_clone_and_repeated_vm_calls_stay_flat() {
    // 1. Clone + Concat + Drop across 128 repeated entries with NO VM reset.
    let mut module = VbcModule::new("t6962_mutate".into());
    module.header.version_major = verum_vbc::format::VERSION_MAJOR;
    module.header.version_minor = verum_vbc::format::VERSION_MINOR;
    let suffix_str = module.intern_string("-tail-λ");
    let suffix_k = module.add_constant(Constant::String(suffix_str));
    let mut desc = FunctionDescriptor::new(StringId::EMPTY);
    desc.id = FunctionId(0);
    desc.register_count = 4;
    desc.return_type = TypeRef::Concrete(TypeId::TEXT);
    for op in [
        Instruction::CloneTyped {
            dst: Reg(1),
            src: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        Instruction::LoadK { dst: Reg(2), const_id: suffix_k.0 },
        Instruction::Concat { dst: Reg(3), a: Reg(1), b: Reg(2) },
        Instruction::DropTyped {
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        Instruction::Ret { value: Reg(3) },
    ] {
        encode_instruction(&op, &mut module.bytecode);
    }
    desc.bytecode_length = module.bytecode.len() as u32;
    let id = module.add_function(desc);
    let mut drop_desc = FunctionDescriptor::new(StringId::EMPTY);
    drop_desc.id = FunctionId(1);
    drop_desc.register_count = 2;
    drop_desc.return_type = TypeRef::Concrete(TypeId::UNIT);
    let drop_start = module.bytecode.len();
    for op in [
        Instruction::DropTyped {
            src: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        Instruction::LoadUnit { dst: Reg(1) },
        Instruction::Ret { value: Reg(1) },
    ] {
        encode_instruction(&op, &mut module.bytecode);
    }
    drop_desc.bytecode_offset = drop_start as u32;
    drop_desc.bytecode_length = (module.bytecode.len() - drop_start) as u32;
    let drop_id = module.add_function(drop_desc);
    module.header.function_table_count = 2;
    let mut vm = Interpreter::new(Arc::new(module));

    let src_obj = vm.state.heap.alloc_text(b"immutable-prefix-value").unwrap();
    let src = Value::from_ptr(src_obj.as_ptr().cast::<u8>());
    // First call populates the cached MODULE_LITERAL for "-tail-λ"; every
    // subsequent call must leave live heap bytes & object count strictly flat.
    let first = vm.execute_function_with_args(id, &[src]).unwrap();
    assert_eq!(read_text_bytes(first), "immutable-prefix-value-tail-λ".as_bytes());
    vm.execute_function_with_args(drop_id, &[first]).unwrap();
    let base_live = (vm.state.heap.allocated(), vm.state.heap.object_count());

    for _ in 0..128 {
        let result = vm.execute_function_with_args(id, &[src]).unwrap();
        assert_eq!(read_text_bytes(result), "immutable-prefix-value-tail-λ".as_bytes());
        assert_eq!(read_text_bytes(src), b"immutable-prefix-value");
        vm.execute_function_with_args(drop_id, &[result]).unwrap();
        assert_eq!((vm.state.heap.allocated(), vm.state.heap.object_count()), base_live);
    }
    vm.execute_function_with_args(drop_id, &[src]).unwrap();
    // Only the single cached MODULE_LITERAL ("-tail-λ") remains on the heap.
    assert_eq!(vm.state.heap.object_count(), 1);

    // 2. Truncate a TEXT_INLINE clone (cap = 11, len -> 4) then AppendReserved("XYZ") in place.
    let mut mod_append = VbcModule::new("t6962_append_reserved".into());
    mod_append.header.version_major = verum_vbc::format::VERSION_MAJOR;
    mod_append.header.version_minor = verum_vbc::format::VERSION_MINOR;
    let add_str = mod_append.intern_string("XYZ");
    let add_k = mod_append.add_constant(Constant::String(add_str));
    let mut desc2 = FunctionDescriptor::new(StringId::EMPTY);
    desc2.id = FunctionId(0);
    desc2.register_count = 3;
    desc2.return_type = TypeRef::Concrete(TypeId::TEXT);
    for op in [
        Instruction::LoadK { dst: Reg(1), const_id: add_k.0 },
        Instruction::TextExtended {
            sub_op: TextSubOpcode::AppendReserved as u8,
            operands: vec![2u8, 0u8, 1u8],
        },
        Instruction::Ret { value: Reg(0) },
    ] {
        encode_instruction(&op, &mut mod_append.bytecode);
    }
    desc2.bytecode_length = mod_append.bytecode.len() as u32;
    let append_id = mod_append.add_function(desc2);
    mod_append.header.function_table_count = 1;

    let mut vm2 = Interpreter::new(Arc::new(mod_append));
    let clone_src = vm2.state.heap.alloc_text(b"hello-world").unwrap();
    let clone_src_val = Value::from_ptr(clone_src.as_ptr().cast::<u8>());
    let cloned = clone_text_via_vm(&mut vm2, clone_src_val);
    // Simulate `truncate(4)` on the cloned TEXT_INLINE (cap stays 11).
    // SAFETY: live TEXT_INLINE clone owned solely by this test.
    unsafe {
        let fields = cloned.as_ptr::<u8>().add(OBJECT_HEADER_SIZE).cast::<Value>();
        fields.add(1).write(Value::from_i64(4));
        let bytes = (*fields).as_ptr::<u8>();
        bytes.add(4).write(0);
    }
    let appended = vm2.execute_function_with_args(append_id, &[cloned]).unwrap();
    assert_eq!(appended, cloned);
    assert_eq!(read_text_bytes(appended), b"hellXYZ");
    assert_eq!(read_trailing_nul(appended), 0);
    assert_eq!(read_text_bytes(clone_src_val), b"hello-world");
    drop_text_via_vm(&mut vm2, appended);
    drop_text_via_vm(&mut vm2, clone_src_val);
    assert_eq!(vm2.state.heap.allocated(), 0);
    assert_eq!(vm2.state.heap.object_count(), 0);
}

#[test]
fn t6962_stack_unwinding_retires_cloned_text_inline_without_leaks() {
    // Compute exact byte offset from TryBegin (pc=0) to the DropTyped handler.
    let body = [
        Instruction::CloneTyped {
            dst: Reg(1),
            src: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        Instruction::LoadI { dst: Reg(2), value: 42 },
        Instruction::Throw { error: Reg(2) },
        Instruction::TryEnd,
    ];
    let mut body_bytes = Vec::new();
    for op in &body {
        encode_instruction(op, &mut body_bytes);
    }
    let handler_offset = body_bytes.len() as i32;
    let mut ops = Vec::with_capacity(body.len() + 3);
    ops.push(Instruction::TryBegin { handler_offset });
    ops.extend(body);
    ops.push(Instruction::DropTyped {
        src: Reg(1),
        type_ref: TypeRef::Concrete(TypeId::TEXT),
    });
    ops.push(Instruction::RethrowException);

    let (module, fn_id) = build_module(3, TypeRef::Concrete(TypeId::INT), &ops);
    let mut vm = Interpreter::new(module);
    let src_obj = vm
        .state
        .heap
        .alloc_text(b"unwound-payload-spanning-medium-slab-class-exceeding-sixty-four-bytes!!")
        .unwrap();
    let src = Value::from_ptr(src_obj.as_ptr().cast::<u8>());
    let before = (vm.state.heap.allocated(), vm.state.heap.object_count());

    for _ in 0..32 {
        let err = vm.execute_function_with_args(fn_id, &[src]).unwrap_err();
        assert!(err.to_string().contains("42") || err.to_string().contains("Unhandled") || err.to_string().contains("exception"), "{err}");
        assert_eq!((vm.state.heap.allocated(), vm.state.heap.object_count()), before);
    }
    assert_eq!(
        read_text_bytes(src),
        b"unwound-payload-spanning-medium-slab-class-exceeding-sixty-four-bytes!!"
    );
    drop_text_via_vm(&mut vm, src);
    assert_eq!(vm.state.heap.allocated(), 0);
    assert_eq!(vm.state.heap.object_count(), 0);
}
