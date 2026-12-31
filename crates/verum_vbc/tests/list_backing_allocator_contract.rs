//! T1517: allocator addresses and canonical List backing share one pointer contract.
#![cfg(feature = "codegen")]
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::instruction::{Instruction as I, MemSubOpcode as M, Reg};
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::types::StringId;
use verum_vbc::value::Value;

fn execute(module: VbcModule, id: FunctionId) -> Value {
    Interpreter::new(Arc::new(module))
        .execute_function(id)
        .expect("contract execution")
}
fn source(body: &str) -> Value {
    let source = format!("fn probe() -> Int {{ {body} }}");
    let ast = Parser::new(&source).parse_module().expect("source syntax");
    let module = VbcCodegen::with_config(CodegenConfig::new("contract"))
        .compile_module(&ast)
        .expect("compile source");
    let id = module
        .functions
        .iter()
        .find(|f| {
            module
                .strings
                .get(f.name)
                .is_some_and(|n| n.ends_with("probe"))
        })
        .unwrap()
        .id;
    execute(module, id)
}
fn mem(sub_op: M, registers: &[u8]) -> I {
    I::MemExtended {
        sub_op: sub_op as u8,
        operands: registers.to_vec(),
    }
}
fn operations(ops: &[I]) -> Value {
    execute(operation_module(ops), FunctionId(0))
}
fn operation_module(ops: &[I]) -> VbcModule {
    let mut module = VbcModule::new("backing".to_owned());
    for op in ops {
        verum_vbc::bytecode::encode_instruction(op, &mut module.bytecode);
    }
    let mut f = FunctionDescriptor::new(StringId::EMPTY);
    f.id = FunctionId(0);
    f.register_count = 12;
    f.bytecode_length = module.bytecode.len() as u32;
    module.functions.push(f);
    module
}
#[test]
fn source_raw_allocation_accepts_integer_address_for_deallocation() {
    assert_eq!(source(r#"let p = @intrinsic("alloc", 8, 8); let address = p as Int; @intrinsic("dealloc", address as &unsafe Byte, 8, 8); 37"#).as_i64(),37);
}
#[test]
fn source_raw_allocation_accepts_integer_address_for_reallocation() {
    assert_eq!(source(r#"let p = @intrinsic("alloc", 8, 8); let address = p as Int; let next = @intrinsic("realloc", address as &unsafe Byte, 8, 16, 8); @intrinsic("dealloc", next, 16, 8); 37"#).as_i64(),37);
}
#[test]
fn source_null_pointer_deallocation_is_a_noop() {
    assert_eq!(
        source(r#"@intrinsic("dealloc", null_ptr(), 0, 8); 37"#).as_i64(),
        37
    );
}
#[test]
fn canonical_data_address_deallocation_leaves_heap_owned_backing_live() {
    assert_eq!(
        operations(&[
            I::NewList {
                dst: Reg(0),
                capacity_hint: 4
            },
            I::LoadI {
                dst: Reg(1),
                value: 37
            },
            I::ListPush {
                list: Reg(0),
                val: Reg(1)
            },
            I::GetF {
                dst: Reg(2),
                obj: Reg(0),
                field_idx: 2
            },
            I::LoadI {
                dst: Reg(3),
                value: 32
            },
            I::LoadI {
                dst: Reg(4),
                value: 8
            },
            mem(M::Dealloc, &[2, 3, 4]),
            mem(M::DerefValue, &[5, 2]),
            I::Ret { value: Reg(5) }
        ])
        .as_i64(),
        37
    );
}

#[test]
fn escaped_default_backing_survives_growth_and_reentry() {
    use verum_common::{
        List,
        layout::{DEFAULT_COLLECTION_CAPACITY, OBJECT_HEADER_SIZE, VALUE_SLOT_SIZE},
    };
    use verum_vbc::types::TypeId;

    // Both lists finish at the same capacity. Only one replaces its first
    // backing after GetF has exposed the address of element zero.
    let run = |capacity_hint: u16| {
        let mut ops = List::from_iter([
            I::NewList {
                dst: Reg(0),
                capacity_hint,
            },
            I::LoadI {
                dst: Reg(1),
                value: 37,
            },
            I::ListPush {
                list: Reg(0),
                val: Reg(1),
            },
            I::GetF {
                dst: Reg(2),
                obj: Reg(0),
                field_idx: 2,
            },
        ]);
        for _ in 0..DEFAULT_COLLECTION_CAPACITY {
            ops.push(I::ListPush {
                list: Reg(0),
                val: Reg(1),
            });
        }
        ops.push(I::Ret { value: Reg(2) });
        let mut vm = Interpreter::new(Arc::new(operation_module(&ops)));
        let mut saved = List::new();
        let mut charges = List::new();
        for _ in 0..2 {
            let before = vm.state.heap.allocated();
            let count = vm.state.heap.object_count();
            let address = vm.execute_function(FunctionId(0)).expect("escaped address");
            assert!(address.is_int());
            let data = address.as_i64() as *mut u8;
            let object = vm.state.heap.get_object(data).expect("live backing");
            assert_eq!(object.type_id(), TypeId::LIST);
            let slots = if capacity_hint == 0 {
                DEFAULT_COLLECTION_CAPACITY
            } else {
                u64::from(capacity_hint)
            };
            assert_eq!(u64::from(object.header().size), slots * VALUE_SLOT_SIZE);
            saved.push((data, object.generation(), object.epoch()));
            for &(ptr, generation, epoch) in &saved {
                let live = vm.state.heap.get_object(ptr).expect("previous export");
                assert_eq!((live.generation(), live.epoch()), (generation, epoch));
            }
            charges.push((
                vm.state.heap.allocated() - before,
                vm.state.heap.object_count() - count,
            ));
        }
        charges
    };
    let grown = run(0);
    let reserved = run(u16::try_from(2 * DEFAULT_COLLECTION_CAPACITY).unwrap());
    let one_backing = (OBJECT_HEADER_SIZE + DEFAULT_COLLECTION_CAPACITY * VALUE_SLOT_SIZE) as usize;
    for ((bytes, count), (base, objects)) in grown.into_iter().zip(reserved) {
        assert_eq!((bytes, count), (base + one_backing, objects + 1));
    }
}

#[test]
fn canonical_data_address_reallocation_preserves_first_element() {
    assert_eq!(
        operations(&[
            I::NewList {
                dst: Reg(0),
                capacity_hint: 4
            },
            I::LoadI {
                dst: Reg(1),
                value: 37
            },
            I::ListPush {
                list: Reg(0),
                val: Reg(1)
            },
            I::GetF {
                dst: Reg(2),
                obj: Reg(0),
                field_idx: 2
            },
            I::LoadI {
                dst: Reg(3),
                value: 32
            },
            I::LoadI {
                dst: Reg(4),
                value: 8
            },
            I::LoadI {
                dst: Reg(5),
                value: 64
            },
            mem(M::Realloc, &[6, 2, 3, 5, 4]),
            I::SetF {
                obj: Reg(0),
                field_idx: 2,
                value: Reg(6)
            },
            I::GetF {
                dst: Reg(7),
                obj: Reg(0),
                field_idx: 2
            },
            mem(M::DerefValue, &[8, 7]),
            I::Ret { value: Reg(8) }
        ])
        .as_i64(),
        37
    );
}

#[allow(dead_code)]
#[path = "fixtures/list_storage.rs"]
mod list_storage;

fn list_source(body: &str) -> Value {
    // Keep List's mounts and the actual storage declarations. In particular,
    // list_storage_stride supplies the Int place passed to list_max_len.
    let probe = format!("fn probe() -> Int {{ {body} }}");
    let module = list_storage::compile(&probe, false);
    let id = module.find_function_by_name("probe").expect("List probe");
    execute(module, id)
}

#[test]
fn actual_list_source_shrinks_empty_byte_and_int_lists() {
    for ty in ["Byte", "Int"] {
        assert_eq!(
            list_source(&format!(
                "let mut xs=List<{ty}>.new(); xs.shrink_to_fit(); xs.capacity() + xs.len()"
            ))
            .as_i64(),
            0,
            "{ty}"
        );
    }
}

#[test]
fn actual_list_source_nonempty_shrink_preserves_values() {
    for ty in ["Byte", "Int"] {
        assert_eq!(list_source(&format!("let mut xs=List<{ty}>.new(); xs.push(37); xs.push(41); xs.shrink_to_fit(); if xs.capacity()==2 && xs.len()==2 {{ (xs[0] as Int)+(xs[1] as Int) }} else {{ 0 }}")).as_i64(),78,"{ty}");
    }
}

#[test]
fn source_raw_pointer_tag_allocation_still_deallocates() {
    assert_eq!(
        source(r#"let p = @intrinsic("alloc", 8, 8); @intrinsic("dealloc", p, 8, 8); 37"#).as_i64(),
        37
    );
}

#[test]
fn actual_list_source_can_push_after_zero_capacity() {
    for ty in ["Byte", "Int"] {
        assert_eq!(
            list_source(&format!(
                "let mut xs=List<{ty}>.new(); xs.shrink_to_fit(); xs.push(37); xs[0] as Int"
            ))
            .as_i64(),
            37,
            "{ty}"
        );
    }
}
#[test]
fn actual_list_source_reserve_after_zero_keeps_compiled_pointer_and_index_in_agreement() {
    assert_eq!(list_source(r#"let mut xs=List<Int>.new(); xs.shrink_to_fit(); xs.reserve(64); xs.push(37); let raw = @intrinsic("ptr_read", xs.ptr); if raw == xs[0] { 37 } else { 0 }"#).as_i64(),37);
}

#[test]
fn packed_byte_nonempty_shrink_preserves_three_elements() {
    assert_eq!(list_source("let mut xs=List<Byte>.new(); xs.push(37); xs.push(41); xs.push(43); xs.shrink_to_fit(); (xs[0] as Int)+(xs[1] as Int)+(xs[2] as Int)").as_i64(),121);
}

#[test]
fn range_and_index_write_agree_for_managed_and_raw_backing() {
    for ty in ["Byte", "Int"] {
        for setup in ["", "xs.shrink_to_fit(); xs.reserve(64);"] {
            assert_eq!(list_source(&format!("let mut xs=List<{ty}>.new(); {setup} xs.push(37); xs.push(41); xs[1]=43; let copied=xs[0..2]; (xs[1] as Int)*1000+(copied[1] as Int)")).as_i64(),43043,"{ty}: {setup}");
        }
    }
}

#[test]
fn mutable_slice_keeps_raw_backing_aliases() {
    for ty in ["Byte", "Int"] {
        assert_eq!(
            list_source(&format!(
                "let mut xs=List<{ty}>.new(); xs.shrink_to_fit(); xs.reserve(64); xs.push(37); xs.push(41); let part=&mut xs[0..2]; part[1]=43; xs[1] as Int"
            )).as_i64(),
            43,
            "{ty}"
        );
    }
}
