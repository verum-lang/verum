//! Regression tests for T2405: preserve declared identities of imported
//! protocol methods and lifetime hooks (`drop_fn`, `clone_fn`, `protocols`,
//! `blanket_implementations`) across archive wire round-trip, validation,
//! linking, and dispatch.

use verum_vbc::deserialize::deserialize_archive_member_validated;
use verum_vbc::linker::{LinkError, VbcLinker};
use verum_vbc::module::{
    FunctionDescriptor, FunctionId, VbcModule, XMOD_CALL_ID_BAND_BASE,
};
use verum_vbc::serialize::serialize_module;
use verum_vbc::types::{
    ProtocolId, ProtocolImpl, StringId, TypeDescriptor, TypeId, TypeKind,
};
use verum_vbc::validate::validate_module;

fn make_empty_fn(module: &mut VbcModule, id: u32, name: &str, origin: &str) -> FunctionDescriptor {
    let mut desc = FunctionDescriptor::new(module.intern_string(name));
    desc.id = FunctionId(id);
    desc.origin_module = Some(module.intern_string(origin));
    desc.register_count = 2;
    let mut code = Vec::new();
    verum_vbc::bytecode::encode_instructions_with_fixup(
        &[verum_vbc::instruction::Instruction::RetV],
        &mut code,
    );
    desc.bytecode_offset = module.append_bytecode(&code);
    desc.bytecode_length = code.len() as u32;
    desc
}

fn make_drop_protocol(module: &mut VbcModule, id: TypeId) -> TypeDescriptor {
    let mut proto = TypeDescriptor::default();
    proto.id = id;
    proto.name = module.intern_string("Drop");
    proto.origin_module = Some(module.intern_string("core.base.protocols"));
    proto.kind = TypeKind::Protocol;
    proto
}

fn make_signal_watch(
    module: &mut VbcModule,
    id: TypeId,
    proto_id: ProtocolId,
    drop_slot: Option<u32>,
    method_slot: u32,
) -> TypeDescriptor {
    let mut ty = TypeDescriptor::default();
    ty.id = id;
    ty.name = module.intern_string("SignalWatch");
    ty.origin_module = Some(module.intern_string("core.sys.darwin.signal_watch"));
    ty.kind = TypeKind::Record;
    ty.drop_fn = drop_slot;
    ty.protocols.push(ProtocolImpl {
        source_implementation: None,
        protocol: proto_id,
        methods: vec![method_slot],
        associated_types: Vec::new(),
        application: None,
        protocol_args_text: Vec::new(),
        type_param_fn_bounds: Vec::new(),
    });
    ty
}

fn sync_counts(module: &mut VbcModule) {
    module.header.type_table_count = module.types.len() as u32;
    module.header.function_table_count = module.functions.len() as u32;
    module.header.constant_pool_count = module.constants.len() as u32;
}

#[test]
fn unbound_symbolic_vtable_slot_is_rejected_in_both_archive_member_and_module() {
    let mut module = VbcModule::new("consumer".to_string());
    let drop_proto_id = TypeId(TypeId::FIRST_USER);
    let watch_id = TypeId(TypeId::FIRST_USER + 1);
    let drop_proto = make_drop_protocol(&mut module, drop_proto_id);
    module.add_type(drop_proto);
    // Reproduces the exact T2405 defect shape: Drop.methods = [4290772985] with
    // NO external_function_names binding and drop_fn = None.
    let watch = make_signal_watch(
        &mut module,
        watch_id,
        ProtocolId(drop_proto_id.0),
        None,
        4_290_772_985,
    );
    module.add_type(watch);
    sync_counts(&mut module);

    let wire = serialize_module(&module).expect("serialize test module");
    assert!(
        deserialize_archive_member_validated(&wire).is_err(),
        "unbound symbolic protocol slot 4290772985 must fail archive-member validation"
    );
    assert!(
        validate_module(&module).is_err(),
        "unbound symbolic protocol slot 4290772985 must fail executable validation"
    );
}

#[test]
fn consumer_before_definition_upgrades_symbolic_hooks_to_concrete_and_validates() {
    let xmod_drop = XMOD_CALL_ID_BAND_BASE + 7;

    // Consumer entry: declares SignalWatch with symbolic xmod drop_fn & Drop.methods
    // backed by external_function_names.
    let mut consumer = VbcModule::new("core.scope_probe".to_string());
    let c_drop_id = TypeId(TypeId::FIRST_USER);
    let c_watch_id = TypeId(TypeId::FIRST_USER + 1);
    let c_drop = make_drop_protocol(&mut consumer, c_drop_id);
    consumer.add_type(c_drop);
    let c_watch = make_signal_watch(
        &mut consumer,
        c_watch_id,
        ProtocolId(c_drop_id.0),
        Some(xmod_drop),
        xmod_drop,
    );
    consumer.add_type(c_watch);
    let ext_sid: StringId =
        consumer.intern_string("core.sys.darwin.signal_watch.SignalWatch.drop");
    consumer
        .external_function_names
        .push((FunctionId(xmod_drop), ext_sid));
    sync_counts(&mut consumer);

    let consumer_wire = serialize_module(&consumer).expect("serialize consumer");
    let consumer = deserialize_archive_member_validated(&consumer_wire)
        .expect("consumer archive member with named symbolic Drop binding must validate");

    // Definition entry: owns concrete SignalWatch.drop at local FunctionId(0).
    let mut def = VbcModule::new("core.sys.darwin.signal_watch".to_string());
    let d_drop_id = TypeId(TypeId::FIRST_USER);
    let d_watch_id = TypeId(TypeId::FIRST_USER + 1);
    let d_drop = make_drop_protocol(&mut def, d_drop_id);
    def.add_type(d_drop);
    let drop_fn = make_empty_fn(&mut def, 0, "SignalWatch.drop", "core.sys.darwin.signal_watch");
    def.add_function(drop_fn);
    let d_watch = make_signal_watch(
        &mut def,
        d_watch_id,
        ProtocolId(d_drop_id.0),
        Some(0),
        0,
    );
    def.add_type(d_watch);
    sync_counts(&mut def);

    // Link consumer FIRST, definition SECOND: concrete must beat symbolic!
    let mut linker = VbcLinker::new("aarch64-apple-darwin");
    linker.add_user_module(consumer).unwrap();
    linker.add_user_module(def).unwrap();
    let linked = linker.finalize();

    validate_module(&linked).expect("linked consumer + definition module must validate");
    let watch = linked
        .types
        .iter()
        .find(|t| linked.get_string(t.name) == Some("SignalWatch"))
        .expect("SignalWatch descriptor present");
    let drop_id = watch.drop_fn.expect("concrete drop_fn preserved");
    assert!(
        (drop_id as usize) < linked.functions.len(),
        "drop_fn must resolve to concrete function slot, got {drop_id}"
    );
    assert_eq!(watch.protocols[0].methods, vec![drop_id]);
}

#[test]
fn finalize_rewrites_symbolic_hooks_even_when_def_only_publishes_function_and_missing_def_fails() {
    let xmod_drop = XMOD_CALL_ID_BAND_BASE + 11;

    let build_consumer = || {
        let mut consumer = VbcModule::new("core.scope_probe".to_string());
        let c_drop_id = TypeId(TypeId::FIRST_USER);
        let c_watch_id = TypeId(TypeId::FIRST_USER + 1);
        let c_drop = make_drop_protocol(&mut consumer, c_drop_id);
        consumer.add_type(c_drop);
        let c_watch = make_signal_watch(
            &mut consumer,
            c_watch_id,
            ProtocolId(c_drop_id.0),
            Some(xmod_drop),
            xmod_drop,
        );
        consumer.add_type(c_watch);
        let ext_sid = consumer.intern_string("core.sys.darwin.signal_watch.SignalWatch.drop");
        consumer
            .external_function_names
            .push((FunctionId(xmod_drop), ext_sid));
        sync_counts(&mut consumer);
        consumer
    };

    // 1. Linked with definition function present (even without duplicating SignalWatch type):
    let mut def_fn_only = VbcModule::new("core.sys.darwin.signal_watch".to_string());
    let drop_fn = make_empty_fn(
        &mut def_fn_only,
        0,
        "SignalWatch.drop",
        "core.sys.darwin.signal_watch",
    );
    def_fn_only.add_function(drop_fn);
    sync_counts(&mut def_fn_only);

    let mut linker_ok = VbcLinker::new("aarch64-apple-darwin");
    linker_ok.add_user_module(build_consumer()).unwrap();
    linker_ok.add_user_module(def_fn_only).unwrap();
    let linked_ok = linker_ok.finalize();
    validate_module(&linked_ok)
        .expect("finalize must rewrite symbolic hook to resolved concrete FunctionId");
    let watch = linked_ok
        .types
        .iter()
        .find(|t| linked_ok.get_string(t.name) == Some("SignalWatch"))
        .unwrap();
    assert_eq!(watch.drop_fn, Some(0));
    assert_eq!(watch.protocols[0].methods, vec![0]);

    // 2. Linked with ONLY an unrelated homonym in another module: must NOT match and must fail!
    let mut homonym = VbcModule::new("other.unrelated".to_string());
    let bogus = make_empty_fn(&mut homonym, 0, "SignalWatch.drop", "other.unrelated");
    homonym.add_function(bogus);
    sync_counts(&mut homonym);

    let mut linker_missing = VbcLinker::new("aarch64-apple-darwin");
    linker_missing.add_user_module(build_consumer()).unwrap();
    linker_missing.add_user_module(homonym).unwrap();
    let linked_missing = linker_missing.finalize();
    assert!(
        validate_module(&linked_missing).is_err(),
        "missing foreign implementation (only unrelated homonym present) must fail validation"
    );
}

#[test]
fn conflicting_concrete_drop_hooks_fail_to_link() {
    let make_entry = |mod_name: &str, fn_name: &str| {
        let mut m = VbcModule::new(mod_name.to_string());
        let drop_id = TypeId(TypeId::FIRST_USER);
        let watch_id = TypeId(TypeId::FIRST_USER + 1);
        let d_proto = make_drop_protocol(&mut m, drop_id);
        m.add_type(d_proto);
        let f = make_empty_fn(&mut m, 0, fn_name, mod_name);
        m.add_function(f);
        let w = make_signal_watch(&mut m, watch_id, ProtocolId(drop_id.0), Some(0), 0);
        m.add_type(w);
        sync_counts(&mut m);
        m
    };

    let mut linker = VbcLinker::new("aarch64-apple-darwin");
    linker
        .add_user_module(make_entry("mod_a", "SignalWatch.drop"))
        .unwrap();
    let err = linker
        .add_user_module(make_entry("mod_b", "SignalWatch.drop_alt"))
        .expect_err("distinct concrete drop_fn hooks on the same nominal type must conflict");
    assert!(
        matches!(err, LinkError::ConflictingImplementation { kind: "drop_fn", .. }),
        "expected ConflictingImplementation for drop_fn, got {err:?}"
    );
}
