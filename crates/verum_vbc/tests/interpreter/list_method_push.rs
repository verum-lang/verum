//! Both method selectors transfer the precise incoming Text. The internal
//! stores used by insert and extend must keep their own argument conventions.
use super::{
    InterpreterState, Reg, RegRange, Storage, Value, dispatch_array_method,
    dispatch_primitive_method,
};
use crate::{
    VbcModule, interpreter::dispatch_table::handlers::list_storage::DirectList, module::FunctionId,
};

fn frame() -> InterpreterState {
    let mut s = InterpreterState::new(VbcModule::new("method_append".into()).into());
    s.registers.prepare_entry();
    s.call_stack
        .push_frame(FunctionId(0), 4, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(4);
    s
}

#[test]
fn extend_selects_only_resizable_receivers_and_keeps_fixed_sources() {
    use crate::{interpreter::dispatch_table::handlers::heap_helpers, types::TypeId};

    let mut s = frame();
    let source = s
        .heap
        .alloc_array_prefix(TypeId::ARRAY, 2, 2, Value::from_i64(42))
        .unwrap();
    let fixed = Value::from_ptr(source.as_ptr());
    let list = Storage::List.construct(&mut s, 2).unwrap();
    let packed = heap_helpers::alloc_byte_list_packed(&mut s, &[7]).unwrap();
    let args = RegRange::new(Reg(1), 1);
    // An empty source still exercises selection without any writes.
    s.set_reg(Reg(1), list);
    let before = s.heap.stats().total_allocs;
    let mut extend = |receiver, range| {
        dispatch_array_method(&mut s, receiver, receiver, "extend", &range, None).unwrap()
    };
    assert_eq!(extend(fixed, args), None);
    for receiver in [list, packed] {
        for arity in [0, 2] {
            assert_eq!(extend(receiver, RegRange::new(Reg(1), arity)), None);
        }
        assert_eq!(extend(receiver, args), Some(Value::unit()));
    }
    s.set_reg(Reg(1), fixed);
    for receiver in [list, packed] {
        let result = dispatch_array_method(&mut s, receiver, receiver, "extend", &args, None);
        assert_eq!(result.unwrap(), Some(Value::unit()));
    }
    let values = DirectList::borrow(&s, list).unwrap();
    assert_eq!(values.len(), 2);
    assert_eq!(values.get(0).unwrap().try_as_i64(), Some(42));
    assert_eq!(values.get(1).unwrap().try_as_i64(), Some(42));
    s.set_reg(Reg(0), packed);
    assert_eq!(heap_helpers::extract_byte_slice(&s, 0, 0).unwrap(), [7, 42, 42]);
    assert_eq!(s.heap.stats().total_allocs, before);
}

#[test]
fn push_selectors_transfer_text_once_and_preserve_the_old_buffer_alias() {
    for primitive in [false, true] {
        let mut s = frame();
        let (owner, first) = Storage::List.allocate(&mut s, 1).unwrap();
        let list = Value::from_ptr(owner.as_ptr());
        let old = Value::from_ptr(first.as_ptr());
        let identity = (first.generation(), first.epoch());
        s.set_reg(Reg(0), list);
        s.set_reg(Reg(3), old);
        let inline = Value::from_small_string("one").unwrap();
        let text = s.heap.alloc_text_copy(b"a longer argument").unwrap();
        let element = Value::from_ptr(text.as_ptr());
        let args = RegRange::new(Reg(1), 1);
        let before = s.heap.stats().total_allocs;
        for arg in [inline, element] {
            s.set_reg(args.start, arg);
            let depth = s.call_stack.depth();
            s.transient.local_lists.begin_method(depth, false);
            s.transient.local_lists.issuing_detach(depth, Reg(0), args);
            let result = if primitive {
                dispatch_primitive_method(&mut s, &list, "push", &args, None, None)
            } else {
                dispatch_array_method(&mut s, list, list, "push", &args, None)
            };
            s.transient.local_lists.end_method();
            assert_eq!(result.unwrap(), Some(Value::unit()));
            assert_eq!(s.get_reg(args.start).to_bits(), arg.to_bits());
        }
        // One growth, no re-clone, no element drop, no retirement permission.
        assert_eq!(s.heap.stats().total_allocs - before, 1);
        let after = DirectList::borrow(&s, list).unwrap();
        assert_eq!(after.len(), 2);
        assert_eq!(after.get(0).unwrap().to_bits(), inline.to_bits());
        assert_eq!(after.get(1).unwrap().to_bits(), element.to_bits());
        assert!(s.heap.contains(text.as_ptr()));
        let alias = s.get_reg(Reg(3)).as_ptr::<u8>();
        let view = s.heap.exact_backing(alias).unwrap();
        let prior = s.heap.get_object(view.data).unwrap();
        assert_eq!((prior.generation(), prior.epoch()), identity);
        assert_eq!(prior.data_slice(), &inline.to_bits().to_ne_bytes());
    }
}

#[test]
fn both_push_selectors_preserve_packed_bytes_across_growth() {
    use crate::interpreter::dispatch_table::handlers::heap_helpers;
    for primitive in [false, true] {
        let mut s = frame();
        let list = heap_helpers::alloc_byte_list_packed(&mut s, &[0xa5; 15]).unwrap();
        s.set_reg(Reg(0), list);
        let args = RegRange::new(Reg(1), 1);
        let before = s.heap.stats().total_allocs;
        for byte in [0, 255] {
            s.set_reg(args.start, Value::from_i64(byte));
            let result = if primitive {
                dispatch_primitive_method(&mut s, &list, "push", &args, None, None)
            } else {
                dispatch_array_method(&mut s, list, list, "push", &args, None)
            };
            assert_eq!(result.unwrap(), Some(Value::unit()));
        }
        assert_eq!(s.heap.stats().total_allocs - before, 1);
        let bytes = heap_helpers::extract_byte_slice(&s, 0, 0).unwrap();
        assert_eq!(bytes.len(), 17);
        assert_eq!(&bytes[..15], &[0xa5; 15]);
        assert_eq!(&bytes[15..], &[0, 255]);
    }
}

#[test]
fn internal_stores_keep_the_selected_insert_and_extend_arguments() {
    let mut s = frame();
    let list = Storage::List.construct(&mut s, 1).unwrap();
    let single = RegRange::new(Reg(1), 1);
    s.set_reg(Reg(1), Value::from_i64(7));
    super::push_selected(&mut s, list, crate::TypeId::LIST, single).unwrap();
    s.set_reg(Reg(1), Value::from_i64(0));
    s.set_reg(Reg(2), Value::from_i64(9));
    let pair = RegRange::new(Reg(1), 2);
    dispatch_array_method(&mut s, list, list, "insert", &pair, None)
        .unwrap()
        .unwrap();
    s.set_reg(Reg(1), list);
    dispatch_array_method(&mut s, list, list, "extend", &single, None)
        .unwrap()
        .unwrap();
    let values = DirectList::borrow(&s, list).unwrap();
    assert_eq!(values.len(), 4);
    for (i, expected) in [9, 7, 9, 7].into_iter().enumerate() {
        assert_eq!(values.get(i as i64).unwrap().try_as_i64(), Some(expected));
    }
}

#[test]
fn prepared_values_share_the_slot_writer_without_expanding_scalar_ownership() {
    use crate::interpreter::dispatch_table::handlers::list_storage::DirectAppend;
    use crate::value::Capabilities;

    for cap in [2, 65] {
        let mut s = frame();
        let (owner, backing) = Storage::List.allocate(&mut s, cap).unwrap();
        let list = Value::from_ptr(owner.as_ptr());
        let text = s.heap.alloc_text_copy(b"pre-evaluated element").unwrap();
        let element = Value::from_ptr(text.as_ptr());
        let first = Value::from_i64(-17);
        let before = s.heap.stats().clone();
        {
            let mut numeric = DirectAppend::borrow(&mut s, list).unwrap();
            assert!(!numeric.push(element));
            assert!(numeric.push(first));
        }
        // A live view of the first slot blocks another exclusive batch.
        // The ordinary writer only touches the spare slot and length.
        let loan = s
            .heap
            .project_object_field(backing.as_ptr().addr(), 0, Capabilities::READ_ONLY)
            .unwrap();
        assert!(DirectAppend::borrow(&mut s, list).is_none());
        super::list_push(&mut s, list, owner.type_id(), element).unwrap();
        assert!(s.heap.thin_ref(loan).is_ok());
        let values = DirectList::borrow(&s, list).unwrap();
        assert_eq!(values.len(), 2);
        assert_eq!(values.get(0).unwrap().to_bits(), first.to_bits());
        assert_eq!(values.get(1).unwrap().to_bits(), element.to_bits());
        assert_eq!(s.heap.stats().total_allocs, before.total_allocs);
        assert_eq!(s.heap.stats().total_frees, before.total_frees);
    }
}
