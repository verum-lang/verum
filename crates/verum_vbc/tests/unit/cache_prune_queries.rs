//! Exercise open dispatch before relocation, including cases where matching
//! by bare name alone cannot recover the two distinct protocol rows.
use super::{ClosedWorldWalk, MethodQuery};
use crate::module::{FunctionDescriptor, FunctionId, VbcModule};
use crate::types::{ProtocolId, ProtocolImpl, TypeDescriptor, TypeId, TypeKind};
use verum_common::Maybe;

fn method(m: &mut VbcModule, name: &str, owner: Maybe<TypeId>) -> u32 {
    let mut desc = FunctionDescriptor::new(m.intern_string(name));
    desc.id = FunctionId(m.functions.len() as u32);
    desc.parent_type = owner;
    m.add_function(desc).0
}

fn implementation(protocol: ProtocolId, method: u32) -> ProtocolImpl {
    ProtocolImpl {
        source_implementation: None,
        protocol,
        methods: vec![method],
        associated_types: Default::default(),
        application: None,
        protocol_args_text: Default::default(),
        type_param_fn_bounds: Default::default(),
    }
}

#[test]
fn a_virtual_slot_visits_each_receiver_before_or_after_its_type_scan() {
    let mut m = VbcModule::new("slots".into());
    let receiver = TypeId(TypeId::FIRST_USER);
    let first = method(&mut m, "first", None);
    let second = method(&mut m, "second", None);
    let mut td = TypeDescriptor {
        id: receiver,
        name: m.intern_string("Container"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    td.protocols.push(implementation(ProtocolId(receiver.0 + 1), first));
    td.protocols.push(implementation(ProtocolId(receiver.0 + 2), second));
    m.types.push(td);
    for early in [false, true] {
        let mut walk = ClosedWorldWalk::new(&m, &[]).unwrap();
        let query = MethodQuery::Virtual(1 << 16);
        if early {
            walk.record_method_query(query);
        }
        walk.mark_type_live(receiver);
        walk.drain_types();
        if !early {
            walk.record_method_query(query);
        }
        assert!(walk.reachable_ids.contains(&second));
        assert!(!walk.reachable_ids.contains(&first));
        walk.record_method_query(query);
        assert_eq!(walk.query_order.len(), 1);
        walk.record_method_query(MethodQuery::Virtual(0));
        assert!(walk.reachable_ids.contains(&first));
    }
}

#[test]
fn protocol_queries_do_not_collapse_into_each_other_or_a_bare_query() {
    let mut m = VbcModule::new("app".into());
    let receiver = TypeId(TypeId::FIRST_USER);
    let left = ProtocolId(receiver.0 + 1);
    let right = ProtocolId(receiver.0 + 2);
    let first = method(&mut m, "left_pkg.compute", None);
    let second = method(&mut m, "right_pkg.compute", None);
    let unused = method(&mut m, "unused_pkg.compute", None);
    let mut td = TypeDescriptor {
        id: receiver,
        name: m.intern_string("Boxed"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    td.protocols.push(implementation(left, first));
    td.protocols.push(implementation(right, second));
    m.types.push(td);
    let mut walk = ClosedWorldWalk::new(&m, &[]).unwrap();

    walk.record_bare_method("compute", 0);
    walk.record_protocol_method(left, "compute", 0);
    walk.mark_type_live(receiver);
    walk.record_protocol_method(left, "compute", 0);
    walk.drain_types();
    assert!(walk.reachable_ids.contains(&first));
    assert!(!walk.reachable_ids.contains(&second));
    assert_eq!(walk.query_order.len(), 2);

    walk.record_protocol_method(right, "compute", 0);
    assert!(walk.reachable_ids.contains(&second));
    walk.mark_type_live(receiver);
    walk.drain_types();
    assert!(!walk.reachable_ids.contains(&unused));
    assert_eq!(walk.query_order.len(), 3);
    assert_eq!(walk.scanned_types, walk.keep_types.len());
}

#[test]
fn protocol_inherent_fallback_on_a_descriptorless_builtin_is_order_independent() {
    let mut m = VbcModule::new("app".into());
    let candidate = method(&mut m, "app.Int.compute", Some(TypeId::INT));
    for query_first in [false, true] {
        let mut walk = ClosedWorldWalk::new(&m, &[]).unwrap();
        if !query_first {
            walk.mark_type_live(TypeId::INT);
            walk.drain_types();
        }
        walk.record_protocol_method(ProtocolId(TypeId::FIRST_USER), "compute", 0);
        if query_first {
            assert!(!walk.reachable_ids.contains(&candidate));
            walk.mark_type_live(TypeId::INT);
        }
        walk.drain_types();
        assert!(walk.reachable_ids.contains(&candidate));
    }
}
