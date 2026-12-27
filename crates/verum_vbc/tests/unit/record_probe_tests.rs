//! Exact descriptor authority and bounded work for receiver probes (T1743).

use super::super::net_runtime::try_intercept_tcp_method;
use super::{alloc_declared_record, is_record_typed_as};
use crate::instruction::Reg;
use crate::interpreter::{
    CbgrTarget, CbgrViolationKind, InterpreterError, state::InterpreterState,
};
use crate::module::{FunctionId, VbcModule};
use crate::types::{TypeDescriptor, TypeId, TypeKind};
use crate::value::Value;
use std::cell::Cell;
use std::sync::Arc;

thread_local! {
    static DESCRIPTOR_VISITS: Cell<usize> = const { Cell::new(0) };
}

pub(super) fn record_descriptor_visit() {
    DESCRIPTOR_VISITS.with(|count| count.set(count.get() + 1));
}

fn take_descriptor_visits() -> usize {
    DESCRIPTOR_VISITS.with(|count| count.replace(0))
}

fn add_descriptor(module: &mut VbcModule, id: u32, name: &str) {
    let name = module.intern_string(name);
    module.add_type(TypeDescriptor {
        id: TypeId(id),
        name,
        kind: TypeKind::Record,
        ..TypeDescriptor::default()
    });
}

fn module(entries: &[(u32, &str)]) -> VbcModule {
    let mut module = VbcModule::new("record_probe".into());
    for &(id, name) in entries {
        add_descriptor(&mut module, id, name);
    }
    module
}

fn state(module: VbcModule) -> InterpreterState {
    InterpreterState::new(Arc::new(module))
}

fn record(state: &mut InterpreterState, id: u32) -> Value {
    let object = state.heap.alloc(TypeId(id), 8).expect("owned record");
    // Only the allocator-initialized header is inspected by this probe.
    Value::from_ptr(object.as_ptr() as *mut u8)
}

#[test]
fn exact_names_follow_sparse_ids_in_both_descriptor_orders() {
    for entries in [
        [(901_001, "alpha.Packet"), (37, "beta.Packet")],
        [(37, "beta.Packet"), (901_001, "alpha.Packet")],
    ] {
        let mut state = state(module(&entries));
        let alpha = record(&mut state, 901_001);
        let beta = record(&mut state, 37);
        assert!(is_record_typed_as(&state, alpha, "alpha.Packet"));
        assert!(is_record_typed_as(&state, beta, "beta.Packet"));
        assert!(!is_record_typed_as(&state, alpha, "beta.Packet"));
        assert!(!is_record_typed_as(&state, beta, "alpha.Packet"));
        assert!(!is_record_typed_as(&state, alpha, "Packet"));
        assert!(!is_record_typed_as(&state, beta, "Packet"));
    }
}

#[test]
fn an_absent_type_id_does_not_borrow_another_descriptor_name() {
    let mut state = state(module(&[(91, "TcpStream")]));
    let absent = record(&mut state, 92);
    assert!(!is_record_typed_as(&state, absent, "TcpStream"));
}

#[test]
fn nil_and_non_pointer_receivers_never_visit_descriptors() {
    let state = state(module(&[(91, "TcpStream")]));
    take_descriptor_visits();
    for value in [
        Value::nil(),
        Value::unit(),
        Value::from_i64(91),
        Value::from_bool(true),
        Value::from_ptr(std::ptr::null_mut::<u8>()),
    ] {
        assert!(!is_record_typed_as(&state, value, "TcpStream"));
    }
    assert_eq!(take_descriptor_visits(), 0);
}

#[test]
fn a_later_duplicate_id_cannot_authorize_a_different_name() {
    for entries in [
        [(91, "application.Credentials"), (91, "TcpStream")],
        [(91, "TcpStream"), (91, "application.Credentials")],
    ] {
        let mut state = state(module(&entries));
        let value = record(&mut state, 91);
        assert!(is_record_typed_as(&state, value, entries[0].1));
        assert!(
            !is_record_typed_as(&state, value, entries[1].1),
            "the runtime's first descriptor owns this TypeId"
        );
    }
}

#[test]
fn independent_modules_may_reuse_ids_without_reusing_authority() {
    let mut first = state(module(&[(91, "alpha.Packet")]));
    let mut second = state(module(&[(91, "beta.Packet")]));
    let a = record(&mut first, 91);
    let b = record(&mut second, 91);
    for _ in 0..3 {
        assert!(is_record_typed_as(&first, a, "alpha.Packet"));
        assert!(!is_record_typed_as(&first, a, "beta.Packet"));
        assert!(is_record_typed_as(&second, b, "beta.Packet"));
        assert!(!is_record_typed_as(&second, b, "alpha.Packet"));
    }
}

#[test]
fn cloned_warm_module_keeps_first_authority_and_accepts_new_descriptors() {
    let original = module(&[(91, "alpha.Packet")]);
    assert_eq!(original.type_index_by_id(TypeId(91)), Some(0));
    assert_eq!(original.type_index_by_id(TypeId(92)), None);
    let mut cloned = original.clone();
    add_descriptor(&mut cloned, 91, "shadow.Packet");
    add_descriptor(&mut cloned, 92, "beta.Packet");
    let mut first = state(original);
    let mut second = state(cloned);
    let a = record(&mut second, 91);
    let b = record(&mut second, 92);
    let absent = record(&mut first, 92);
    assert!(is_record_typed_as(&second, a, "alpha.Packet"));
    assert!(!is_record_typed_as(&second, a, "shadow.Packet"));
    assert!(is_record_typed_as(&second, b, "beta.Packet"));
    assert!(!is_record_typed_as(&first, absent, "beta.Packet"));
}

#[test]
fn decoded_module_rebuilds_the_same_exact_descriptor_authority() {
    let original = module(&[(901_001, "alpha.Packet"), (37, "beta.Packet")]);
    // Warm caches are process-local; the wire carries descriptors, not caches.
    assert_eq!(original.type_index_by_id(TypeId(37)), Some(1));
    let bytes = crate::serialize::serialize_module(&original).expect("serialize descriptors");
    let decoded = crate::deserialize::deserialize_module(&bytes).expect("decode descriptors");
    for module in [original, decoded] {
        let mut state = state(module);
        let value = record(&mut state, 37);
        assert!(is_record_typed_as(&state, value, "beta.Packet"));
        assert!(!is_record_typed_as(&state, value, "alpha.Packet"));
    }
}

#[test]
fn repeated_unrelated_intercepts_do_not_rescan_all_descriptors() {
    const TYPE_COUNT: u32 = 16_384;
    const CALL_COUNT: usize = 128;
    let mut module = module(&[]);
    for id in 0..TYPE_COUNT {
        add_descriptor(&mut module, 1_000_000 + id, "application.Credentials");
    }
    let mut state = state(module);
    let receiver = record(&mut state, 1_000_000 + TYPE_COUNT - 1);
    for (method, argc, probes) in [("inspect", 0, 0), ("close", 1, 0), ("close", 0, 3)] {
        let name = format!("application.Credentials.{method}");
        let mut intercept = || {
            try_intercept_tcp_method(&mut state, &name, method, receiver, 0, argc, 0)
                .expect("unrelated interceptor probe")
        };
        assert!(intercept().is_none()); // Exclude one possible lazy index build.
        take_descriptor_visits();
        for _ in 0..CALL_COUNT {
            assert!(intercept().is_none());
        }
        assert_eq!(
            take_descriptor_visits(),
            CALL_COUNT * probes,
            "{name} with arity {argc} in a module of {TYPE_COUNT} types"
        );
    }
}

#[test]
fn socket_probes_check_arity_before_following_each_register_reference() {
    let mut state = state(module(&[]));
    state.config.cbgr_enabled = true;
    state
        .call_stack
        .push_frame(FunctionId(0), 4, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(4);
    let inner = Value::cbgr_regref(0, state.registers.get_generation(0), false);
    let outer = Value::cbgr_regref(1, state.registers.get_generation(1), false);
    state.set_reg(Reg(1), inner);
    state.registers.bump_generation(0);
    state.set_reg(Reg(0), Value::from_i64(17));
    let cycle = Value::cbgr_regref(2, state.registers.get_generation(2), false);
    state.set_reg(Reg(2), cycle);
    let result = try_intercept_tcp_method(&mut state, "close", "close", cycle, 0, 0, 0);
    assert!(matches!(&result, Err(InterpreterError::InvalidOperand { message })
        if message.contains("unresolved register reference chain")), "{result:?}");
    for (method, arity) in [
        ("send_to", 2),
        ("recv_from", 1),
        ("close", 0),
        ("accept", 0),
        ("local_port", 0),
        ("write", 1),
        ("read", 1),
        ("flush", 0),
    ] {
        for receiver in [inner, outer] {
            let mut probe =
                |count| try_intercept_tcp_method(&mut state, method, method, receiver, 2, count, 0);
            assert!(matches!(probe(arity + 1), Ok(None)), "{method}");
            if arity > 0 {
                assert!(matches!(probe(arity - 1), Ok(None)), "{method}");
            }
            let result = probe(arity);
            assert!(
                matches!(&result, Err(InterpreterError::CbgrPanic { failure, .. })
                    if failure.kind == CbgrViolationKind::GenerationMismatch
                        && failure.target == CbgrTarget::Register(0)),
                "{method}: {result:?}"
            );
        }
    }
}

#[test]
fn forwarded_receive_buffer_needs_write_access_at_each_hop() {
    use super::super::cbgr_helpers::writable_register_value;
    let mut state = state(module(&[]));
    state.call_stack.push_frame(FunctionId(0), 2, 0, Reg(0)).unwrap();
    state.registers.push_frame(2);
    let buffer = record(&mut state, 91);
    state.set_reg(Reg(0), buffer);
    for inner in [false, true] {
        let first = Value::cbgr_regref(0, state.registers.get_generation(0), inner);
        state.set_reg(Reg(1), first);
        for outer in [false, true] {
            let second = Value::cbgr_regref(1, state.registers.get_generation(1), outer);
            let result = writable_register_value(&state, second);
            if inner && outer {
                assert_eq!(result.unwrap().bits(), buffer.bits());
            } else {
                assert!(matches!(result, Err(InterpreterError::CapabilityDenied { .. })));
            }
        }
    }
}

#[test]
fn only_selected_socket_operations_require_their_full_argument_window() {
    let mut state = state(module(&[
        (91, "TcpStream"),
        (92, "UdpSocket"),
        (93, "Other"),
    ]));
    state
        .call_stack
        .push_frame(FunctionId(0), 4, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(4);
    let unrelated = record(&mut state, 93);
    for (id, method, start, count) in [(91, "read", 4, 1), (92, "send_to", 3, 2)] {
        let receiver =
            alloc_declared_record(&mut state, TypeId(id), &[Value::from_i64(-1)]).unwrap();
        let mut probe =
            |value| try_intercept_tcp_method(&mut state, method, method, value, start, count, 0);
        assert!(matches!(probe(unrelated), Ok(None)), "{method}");
        let result = probe(receiver);
        assert!(
            matches!(&result, Err(InterpreterError::InvalidOperand { message })
                if message.contains("socket arguments")),
            "{method}: {result:?}"
        );
    }
}

#[test]
fn editing_an_indexed_descriptor_table_restores_first_declaration_authority() {
    let mut module = module(&[(17, "first.Name"), (17, "second.Name"), (23, "last.Name")]);
    let first_name = |module: &VbcModule, id| module.get_type_name(TypeId(id));
    assert_eq!(module.type_index_by_id(TypeId(17)), Some(0));
    module.types.swap(0, 1);
    assert_eq!(first_name(&module, 17).as_deref(), Some("second.Name"));
    assert_eq!(module.type_index_by_id(TypeId(17)), Some(0));
    module.types[0].id = TypeId(23);
    assert_eq!(module.type_index_by_id(TypeId(17)), Some(1));
    assert_eq!(first_name(&module, 23).as_deref(), Some("second.Name"));
    module.types.remove(0);
    assert_eq!(first_name(&module, 23).as_deref(), Some("last.Name"));
    assert_eq!(module.type_index_by_id(TypeId(23)), Some(1));
    let mut first = module.types[1].clone();
    first.id = TypeId(17);
    module.types.insert(0, first);
    assert_eq!(first_name(&module, 17).as_deref(), Some("last.Name"));
    assert_eq!(module.type_index_by_id(TypeId(23)), Some(2));
}

#[test]
#[ignore = "measures descriptor dispatch on an explicit stdlib archive"]
fn measure_archived_descriptor_lookup() {
    use std::{hint::black_box, time::Instant};
    let path = std::env::var_os("VERUM_TEST_FROZEN_STDLIB").expect("archive path");
    let archive = crate::archive::read_archive_from_file(path).unwrap();
    // The archive can target a different OS than the test runner. Exercise
    // its largest system descriptor table, and fail on any decode error.
    let system = archive.index.iter()
        .filter(|entry| entry.name == "core.sys" || entry.name.starts_with("core.sys."))
        .map(|entry| {
            let module = archive.load_module(&entry.name).unwrap();
            (entry.name.as_str(), module.types.len())
        })
        .filter(|(_, count)| *count > 0)
        .max_by_key(|&(name, count)| (count, name))
        .expect("the archive must contain a system module with type descriptors");
    for name in ["core.base", "core.collections", "core.math", system.0] {
        let mut module = archive.load_module(name).unwrap();
        // Decoding can itself consult the index. A mutable borrow invalidates
        // it, just as it does when a builder prepares to edit descriptors.
        let _ = module.types.as_mut_slice();
        let mut probes: Vec<_> = module.types.iter().map(|descriptor| descriptor.id).collect();
        assert!(!probes.is_empty());
        let n = probes.len();
        for offset in 0..n.div_ceil(4) {
            let absent = TypeId(u32::MAX - offset as u32);
            assert!(module.get_type(absent).is_none());
            probes.push(absent);
        }
        // Interleave successful and absent IDs in a reproducible permutation.
        let mut seed = 1u32;
        for i in (1..probes.len()).rev() {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            probes.swap(i, (seed as usize) % (i + 1));
        }
        let names = |module: &VbcModule| {
            probes.iter().map(|&id| module.get_type(id).map(|d| d.name)).collect::<Vec<_>>()
        };
        let expected: verum_common::List<_> = probes.iter().map(|&id| {
            module.types.iter().find(|desc| desc.id == id).map(|desc| desc.name)
        }).collect();
        assert_eq!(names(&module).as_slice(), expected.as_slice());
        let measure = |module: &VbcModule| {
            let start = Instant::now();
            let mut sum = 0u64;
            let mut count = 0u32;
            for _ in 0..(300_000usize.div_ceil(probes.len())) {
                for &id in &probes {
                    let descriptor = black_box(module).get_type(black_box(id));
                    sum += descriptor.map_or(0, |d| u64::from(d.name.0) + 1);
                    count += 1;
                }
            }
            (start.elapsed(), count, black_box(sum))
        };
        let (linear, count, before) = measure(&module);
        let start = Instant::now();
        module.prepare_type_lookups();
        let build = start.elapsed();
        assert_eq!(names(&module).as_slice(), expected.as_slice());
        let (indexed, _, after) = measure(&module);
        assert_eq!(before, after);
        eprintln!("{name}: {n} descriptors, {count} lookups, build={build:?}, linear={linear:?}, indexed={indexed:?}");
    }
}
