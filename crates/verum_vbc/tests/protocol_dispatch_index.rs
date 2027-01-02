//! Exact dispatch bindings and string offsets, including names that the
//! linker never interned separately from their qualified declarations.

use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, VbcModule,
    bytecode::encode_instructions,
    module::ParamDescriptor,
    stub_ranges::STAGE1_BASE,
    types::{ProtocolId, ProtocolImpl, TypeDescriptor, TypeId, TypeKind},
};

const A: TypeId = TypeId(TypeId::FIRST_USER + 9);
const B: TypeId = TypeId(TypeId::FIRST_USER + 31);
const P: TypeId = TypeId(TypeId::FIRST_USER + 70);
const Q: TypeId = TypeId(TypeId::FIRST_USER + 88);

fn owner(m: &mut VbcModule, id: TypeId, name: &str, kind: TypeKind, protocols: &[TypeId]) {
    let mut ty = TypeDescriptor {
        id,
        name: m.intern_string(name),
        kind,
        ..Default::default()
    };
    for &protocol in protocols {
        ty.protocols.push(ProtocolImpl {
            protocol: ProtocolId(protocol.0),
            methods: Default::default(),
            source_implementation: None,
            application: None,
            associated_types: Default::default(),
            protocol_args_text: Default::default(),
            type_param_fn_bounds: Default::default(),
        });
    }
    m.types.push(ty);
}

fn method(m: &mut VbcModule, name: &str, parent: Option<TypeId>) -> FunctionId {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(m.functions.len() as u32);
    f.parent_type = parent;
    f.params.push(ParamDescriptor::default());
    f.bytecode_offset = m.bytecode.len() as u32;
    f.bytecode_length = encode_instructions(&[Instruction::RetV], &mut m.bytecode) as u32;
    m.add_function(f)
}

// The expected rows are written in (type id, spelling) order. Replaying
// their intern calls independently checks existing offsets and every append.
fn check(m: &mut VbcModule, rows: &[(TypeId, &str, FunctionId)]) {
    let mut expected = m.strings.clone();
    assert_eq!(m.resolve_protocol_dispatch(), rows.len());
    assert_eq!(m.resolved_protocol_dispatch.len(), rows.len());
    for &(ty, bare, target) in rows {
        let sid = expected.intern(bare);
        assert_eq!(m.resolve_protocol_method(ty.0, sid), Some(target), "{bare}");
        assert_eq!(m.resolve_protocol_method_by_name(ty.0, bare), Some(target));
    }
    assert!(m.strings.iter().eq(expected.iter()));
}

#[test]
fn own_body_beats_defaults_then_lowest_slot_wins_independently_of_protocol_order() {
    for protocols in [[P, Q], [Q, P]] {
        let mut m = VbcModule::new("selection".into());
        owner(&mut m, Q, "Second", TypeKind::Protocol, &[]);
        owner(&mut m, P, "First", TypeKind::Protocol, &[]);
        owner(&mut m, A, "Cell", TypeKind::Record, &protocols);
        let second = method(&mut m, "Second.value", Some(Q));
        let first = method(&mut m, "First.value", Some(P));
        let fallback = method(&mut m, "First.other", Some(P));
        let abstract_eq = method(&mut m, "First.eq", Some(P));
        let own = method(&mut m, "Cell.other", Some(A));
        method(&mut m, "Cell.other", Some(A));
        check(
            &mut m,
            &[
                (A, "other", own),
                (A, "value", second),
                (P, "eq", abstract_eq),
                (P, "other", fallback),
                (P, "value", first),
                (Q, "value", second),
            ],
        );
        assert_eq!(m.resolve_protocol_method_by_name(A.0, "eq"), None);
    }
}

#[test]
fn shared_defaults_follow_only_direct_implementations_of_the_first_descriptor() {
    let mut m = VbcModule::new("defaults".into());
    owner(&mut m, A, "Early", TypeKind::Record, &[P, P, Q]);
    owner(&mut m, P, "Provider", TypeKind::Protocol, &[Q]);
    owner(&mut m, B, "Late", TypeKind::Record, &[P]);
    owner(&mut m, P, "Shadow", TypeKind::Protocol, &[]);
    owner(&mut m, Q, "Parent", TypeKind::Protocol, &[]);
    method(&mut m, "Provider.value", None);
    let selected = method(&mut m, "Provider.value", Some(P));
    let eq = method(&mut m, "Provider.eq", Some(P));
    let shadow = method(&mut m, "Shadow.extra", Some(P));
    let marker = method(&mut m, "Parent.marker", Some(Q));
    let rows = [
        (A, "marker", marker),
        (A, "value", selected),
        (B, "value", selected),
        (P, "eq", eq),
        (P, "extra", shadow),
        (P, "marker", marker),
        (P, "value", selected),
        (Q, "marker", marker),
    ];
    check(&mut m, &rows);
    assert_eq!(m.type_index_by_id(P), Some(1));
    check(&mut m, &rows);
}

#[test]
fn unnamed_first_protocol_blocks_defaults_from_a_later_descriptor_with_the_same_id() {
    let mut m = VbcModule::new("missing".into());
    owner(&mut m, P, "", TypeKind::Protocol, &[]);
    owner(&mut m, A, "Cell", TypeKind::Record, &[P]);
    owner(&mut m, P, "Shadow", TypeKind::Protocol, &[]);
    let shadow = method(&mut m, "Shadow.extra", Some(P));
    check(&mut m, &[(P, "extra", shadow)]);
}

#[test]
fn ambiguity_stubs_and_bodyless_entries_cannot_introduce_names() {
    let mut m = VbcModule::new("omissions".into());
    owner(&mut m, A, "a.Packet<T>", TypeKind::Record, &[]);
    owner(&mut m, B, "b.Packet", TypeKind::Record, &[]);
    method(&mut m, "Packet.unclaimed", None);
    method(&mut m, "Packet.mismatch", Some(Q));
    method(&mut m, "packet.shadow", Some(A));
    method(&mut m, "__private.Packet.hidden", Some(A));
    let stub = method(&mut m, "Packet.stub", Some(A));
    m.get_function_mut(stub).unwrap().id = FunctionId(STAGE1_BASE);
    let empty = method(&mut m, "Packet.empty", Some(B));
    m.get_function_mut(empty).unwrap().bytecode_length = 0;
    let a = method(&mut m, "a.Packet<T>.read", Some(A));
    let b = method(&mut m, "b.Packet.read", Some(B));
    check(&mut m, &[(A, "read", a), (B, "read", b)]);
}

#[test]
fn first_winning_spelling_controls_the_utf8_offset_across_owners() {
    let mut m = VbcModule::new("order".into());
    owner(&mut m, B, "Late", TypeKind::Record, &[]);
    owner(&mut m, A, "Early", TypeKind::Record, &[]);
    let known = m.intern_string("z");
    let alpha = method(&mut m, "Late.a", Some(B));
    let late = method(&mut m, "Late.é", Some(B));
    let beta = method(&mut m, "Early.β", Some(A));
    let early = method(&mut m, "Early.é", Some(A));
    let z = method(&mut m, "Early.z", Some(A));
    for _ in 0..3 {
        check(
            &mut m,
            &[
                (A, "z", z),
                (A, "é", early),
                (A, "β", beta),
                (B, "a", alpha),
                (B, "é", late),
            ],
        );
        assert_eq!(m.strings.lookup("z"), Some(known));
    }
}

#[test]
fn rebuilding_forgets_stale_bindings_and_refreshes_the_clone_selector() {
    let mut m = VbcModule::new("rebuild".into());
    owner(&mut m, A, "Cell", TypeKind::Record, &[]);
    let unqualified = method(&mut m, "Cell.read", None);
    check(&mut m, &[(A, "read", unqualified)]);
    owner(&mut m, B, "other.Cell", TypeKind::Record, &[]);
    check(&mut m, &[]);
    let own = method(&mut m, "Cell.clone", Some(B));
    check(&mut m, &[(B, "clone", own)]);
    assert_eq!(m.resolve_clone_method(B.0), Some(own));
    let read = m.intern_string("Cell.read");
    m.get_function_mut(own).unwrap().name = read;
    check(&mut m, &[(B, "read", own)]);
    assert_eq!(m.resolve_clone_method(B.0), None);
}

#[test]
fn a_scalar_alias_needs_the_physical_carrier_and_a_matching_parent() {
    let mut m = VbcModule::new("carrier".into());
    owner(&mut m, TypeId::U8, "UInt8", TypeKind::Primitive, &[]);
    let selected = method(&mut m, "Byte.read", Some(TypeId::U8));
    method(&mut m, "UInt8.read", Some(TypeId::U8));
    method(&mut m, "Byte.other", Some(A));
    check(&mut m, &[(TypeId::U8, "read", selected)]);
}

#[test]
fn qualified_context_lookup_keeps_every_owner_across_append_and_edit() {
    let mut m = VbcModule::new("app".into());
    let name = m.intern_string("Reader");
    let left = m.intern_string("left");
    let right = m.intern_string("right");
    let a = m.intern_string("left.Reader");
    let b = m.intern_string("right.Reader");
    let row = |id, origin| TypeDescriptor {
        id,
        name,
        origin_module: Some(origin),
        kind: TypeKind::Protocol,
        structural_context_methods: Some(Default::default()),
        ..Default::default()
    };
    m.types.push(row(A, left));
    assert_eq!(m.structural_context(a.0).unwrap().id, A);
    assert!(m.structural_context(b.0).is_err());

    // The index already exists. Appending the second declaration spills its
    // positions. A conflicting declaration must affect only its own owner.
    m.types.push(row(B, right));
    assert_eq!(m.structural_context(a.0).unwrap().id, A);
    assert_eq!(m.structural_context(b.0).unwrap().id, B);
    m.types.push(row(P, left));
    assert!(m.structural_context(a.0).is_err());
    assert_eq!(m.structural_context(b.0).unwrap().id, B);

    m.types[2].origin_module = Some(right);
    assert_eq!(m.structural_context(a.0).unwrap().id, A);
    assert!(m.structural_context(b.0).is_err());
}
