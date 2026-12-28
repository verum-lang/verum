//! Source values can be shared. Descriptor identity and applied arguments
//! still belong to the member that actually declares those operands.
use verum_ast::{ItemKind, source_implementation::AssociatedImplementationSource as Source};
use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    archive::{ArchiveBuilder, VbcArchive},
    serialize::serialize_archive_member,
    types::{
        ImplementationApplication, ProtocolId, ProtocolImpl, TypeDescriptor, TypeId, TypeKind,
    },
};

fn implementation(origin: &str, text: &str) -> Source {
    let ast = Parser::new(text).parse_module().unwrap();
    let ItemKind::Impl(declaration) = &ast.items[0].kind else {
        panic!("implementation")
    };
    Source::new(origin.into(), declaration).unwrap()
}

fn image(name: &str, owner: &str, scope: u8, shifted: bool) -> VbcModule {
    let mut m = VbcModule::new(name.into());
    let base = TypeId::FIRST_USER;
    let (pid, rid) = if shifted {
        m.intern_string("different string-table order");
        (base + 1, base)
    } else {
        (base, base + 1)
    };
    let origin_module = Some(m.intern_string(owner));
    let protocol = TypeDescriptor {
        id: TypeId(pid),
        kind: TypeKind::Protocol,
        name: m.intern_string("Visitor"),
        origin_module,
        alignment: 8,
        ..TypeDescriptor::default()
    };
    let mut packet = TypeDescriptor {
        id: TypeId(rid),
        kind: TypeKind::Record,
        name: m.intern_string("Packet"),
        origin_module,
        alignment: 8,
        ..TypeDescriptor::default()
    };
    packet.protocols.push(ProtocolImpl {
        protocol: ProtocolId(pid),
        methods: Default::default(),
        associated_types: Default::default(),
        protocol_args_text: Default::default(),
        type_param_fn_bounds: Default::default(),
        source_implementation: Some(implementation(
            "extensions",
            "implement Visitor for Packet {}",
        )),
        application: Some(ImplementationApplication {
            scope: [scope; 32],
            arguments: Default::default(),
        }),
    });
    packet
        .source_inherent_implementations
        .push(implementation("extensions", "implement Packet {}"));
    if shifted {
        m.types.push(packet);
        m.types.push(protocol);
    } else {
        m.types.push(protocol);
        m.types.push(packet);
    }
    m
}

fn pack(modules: &[VbcModule]) -> VbcArchive {
    let mut builder = ArchiveBuilder::new();
    for module in modules {
        builder.add_module(&module.name, module, &[]).unwrap();
    }
    builder.finish()
}

fn packet(m: &VbcModule) -> &TypeDescriptor {
    m.types
        .iter()
        .find(|ty| m.get_string(ty.name) == Some("Packet"))
        .unwrap()
}

fn headers(m: &VbcModule) -> [&Source; 2] {
    let ty = packet(m);
    [
        ty.protocols[0].source_implementation.as_ref().unwrap(),
        &ty.source_inherent_implementations[0],
    ]
}

fn sharing(a: &VbcModule, b: &VbcModule) -> [bool; 2] {
    let aa = headers(a);
    let bb = headers(b);
    std::array::from_fn(|i| {
        std::ptr::eq(
            aa[i].declaration_ref().unwrap(),
            bb[i].declaration_ref().unwrap(),
        )
    })
}

#[test]
fn receiver_resolves_local_ids_after_reordered_parallel_reads() {
    let archive = pack(&[
        image("left", "api", 7, false),
        image("right", "api", 7, true),
        image("third", "api", 7, false),
    ]);
    for first in [0, 1, 2] {
        let batch = archive.begin_member_batch(first).unwrap();
        let (a, b) = std::thread::scope(|s| {
            let left = s.spawn(|| batch.load_module_by_index(0).unwrap());
            let right = batch.load_module_by_index(1).unwrap();
            (left.join().unwrap(), right)
        });
        let donor = batch.into_first();
        assert_eq!(sharing(&a, &donor), [true, true]);
        assert_eq!(sharing(&b, &donor), [true, true]);
        assert_ne!(packet(&a).name, packet(&b).name);
        assert_ne!(
            packet(&a).protocols[0].protocol,
            packet(&b).protocols[0].protocol
        );
        for (index, module) in [(0, a), (1, b)] {
            let ordinary = archive.load_module_by_index(index).unwrap();
            assert_eq!(sharing(&ordinary, &module), [false, false]);
            assert_eq!(
                serialize_archive_member(&module).unwrap(),
                serialize_archive_member(&ordinary).unwrap()
            );
        }
    }
}

#[test]
fn owner_lookup_limit_never_restricts_the_archive_format() {
    for (size, reused) in [(1024, true), (1025, false)] {
        let owner = "a".repeat(size);
        let archive = pack(&[
            image("first", &owner, 7, false),
            image("other", &owner, 7, true),
        ]);
        let batch = archive.begin_member_batch(0).unwrap();
        let second = batch.load_module_by_index(1).unwrap();
        let first = batch.into_first();
        assert_eq!(sharing(&first, &second), [reused; 2]);
        assert_eq!(headers(&first), headers(&second));
    }
}

#[test]
fn same_envelope_does_not_authorize_a_different_context() {
    let mut profile = image("profile", "api", 7, false);
    profile
        .header
        .flags
        .insert(verum_vbc::format::VbcFlags::SYSTEMS_PROFILE);
    let mut substituted = image("substitution", "api", 7, false);
    substituted.types[1].source_inherent_implementations[0] =
        implementation("other", "implement Packet {}");
    let archive = pack(&[
        image("donor", "api", 7, false),
        image("origin", "other", 7, false),
        image("scope", "api", 8, false),
        profile,
        substituted,
    ]);
    let batch = archive.begin_member_batch(0).unwrap();
    let origin = batch.load_module_by_index(1).unwrap();
    let scope = batch.load_module_by_index(2).unwrap();
    let profile = batch.load_module_by_index(3).unwrap();
    let replaced = batch.load_module_by_index(4).unwrap();
    let donor = batch.into_first();
    assert_eq!(headers(&donor), headers(&origin));
    assert_eq!(headers(&donor), headers(&scope));
    assert_eq!(sharing(&donor, &origin), [false, false]);
    assert_eq!(sharing(&donor, &scope), [false, true]);
    assert_eq!(sharing(&donor, &profile), [false, false]);
    assert_eq!(sharing(&donor, &replaced), [true, false]);
    assert_eq!(headers(&replaced)[1].origin_module(), "other");
}

#[test]
fn exact_replay_boundaries_and_first_failure_are_preserved() {
    let source = image("first", "api", 7, false);
    let carrier = headers(&source)[0];
    let wire = carrier.encode_for_replay().unwrap();
    assert!(carrier.matches_replay(&wire));
    for n in [0, 1, 7, 8, 9, wire.len() - 1] {
        let cut = &wire.as_slice()[..n];
        assert!(!carrier.matches_replay(cut));
        assert!(Source::decode_for_replay(cut).is_err());
    }
    let mut trailer = wire.clone();
    trailer.push(0);
    assert!(!carrier.matches_replay(&trailer));
    let mut invalid = wire.clone();
    invalid[8] = 0xff;
    assert!(!carrier.matches_replay(&invalid));
    let mut changed = wire.clone();
    changed[8] = b'X';
    assert!(!carrier.matches_replay(&changed));
    let mut builder = ArchiveBuilder::new();
    builder.add_module("first", &source, &[]).unwrap();
    let data = serialize_archive_member(&source).unwrap();
    let position = data
        .windows(wire.len())
        .position(|b| b == wire.as_slice())
        .unwrap();
    // The outer fingerprint covers each changed member. A bad source must
    // still fail before checking the inner hash; a bad inner hash must fail
    // even if every source field has an exact match.
    for (label, at) in [
        ("source", position + 8),
        ("content", 72),
        ("dependency", 80),
    ] {
        let mut bytes = data.clone();
        bytes[at] ^= 0x80;
        builder.add_module_data(label, bytes, &[]).unwrap();
    }
    let mut archive = builder.finish();
    archive.index[0].content_hash ^= 1;
    assert!(archive.begin_member_batch(0).is_err());
    archive.index[0].content_hash ^= 1;
    let batch = archive.begin_member_batch(0).unwrap();
    for index in [1, 2, 3, 4] {
        let ordinary = archive.load_module_by_index(index).unwrap_err();
        let pooled = batch.load_module_by_index(index).unwrap_err();
        assert_eq!(ordinary.to_string(), pooled.to_string());
        assert!(archive.begin_member_batch(index).is_err());
    }
}

#[test]
fn repeated_and_over_capacity_rows_keep_the_ordinary_checked_path() {
    let mut many = image("many", "api", 7, false);
    let sample = headers(&many)[1].clone();
    many.types[1].source_inherent_implementations =
        std::iter::repeat_n(sample, 2049).collect::<List<_>>();
    let archive = pack(&[many, image("single", "api", 7, false)]);
    let batch = archive.begin_member_batch(0).unwrap();
    let single = batch.load_module_by_index(1).unwrap();
    let first = batch.into_first();
    assert_eq!(sharing(&first, &single), [true, false]);
    assert_eq!(packet(&first).source_inherent_implementations.len(), 2049);
}

#[test]
fn checked_source_cannot_authorize_bad_local_slots() {
    let mut bad_drop = image("drop", "api", 7, true);
    bad_drop.types[0].drop_fn = Some(41);
    let mut bad_method = image("method", "api", 7, true);
    bad_method.types[0].protocols[0].methods.push(42);
    let ordinary = image("ordinary", "api", 7, true);
    let archive = pack(&[
        image("first", "api", 7, false),
        bad_drop,
        bad_method,
        ordinary,
    ]);
    let batch = archive.begin_member_batch(0).unwrap();
    for index in [1, 2] {
        let plain = archive.load_module_by_index(index).unwrap_err();
        let shared = batch.load_module_by_index(index).unwrap_err();
        assert_eq!(plain.to_string(), shared.to_string());
        assert!(archive.begin_member_batch(index).is_err());
    }
    let last = batch.load_module_by_index(3).unwrap();
    assert_eq!(sharing(&batch.into_first(), &last), [true, true]);
}

#[test]
fn pending_limit_falls_back_in_order_without_losing_protocol_rows() {
    let mut repeated = image("repeated", "api", 7, false);
    let sample = repeated.types[1].protocols[0].clone();
    for _ in 0..256 {
        repeated.types[1].protocols.push(sample.clone());
    }
    let archive = pack(&[image("first", "api", 7, false), repeated]);
    let batch = archive.begin_member_batch(0).unwrap();
    let many = batch.load_module_by_index(1).unwrap();
    let first = batch.into_first();
    let donor = headers(&first)[0];
    assert_eq!(packet(&many).protocols.len(), 257);
    for (i, row) in packet(&many).protocols.iter().enumerate() {
        let source = row.source_implementation.as_ref().unwrap();
        assert_eq!(source, donor);
        assert_eq!(
            std::ptr::eq(
                donor.declaration_ref().unwrap(),
                source.declaration_ref().unwrap()
            ),
            i < 256
        );
    }
    assert_eq!(
        serialize_archive_member(&many).unwrap(),
        serialize_archive_member(&archive.load_module_by_index(1).unwrap()).unwrap()
    );
}

#[test]
fn matching_source_cannot_authorize_a_broken_following_application() {
    use verum_vbc::types::TypeRef;
    let donor = image("donor", "api", 7, false);
    let receiver = image("receiver", "api", 7, true);
    let source = headers(&donor)[0].encode_for_replay().unwrap();
    assert!(headers(&receiver)[0].matches_replay(&source));

    let mut builder = ArchiveBuilder::new();
    builder.add_module("donor", &donor, &[]).unwrap();
    let mut data = serialize_archive_member(&receiver).unwrap();
    let pos = data
        .windows(source.len())
        .position(|b| b == source.as_slice())
        .unwrap();
    let application = pos + source.len();
    assert_eq!(data[application], 1);
    assert_eq!(&data[application + 1..application + 33], &[7; 32]);
    data[application] = 2; // Invalid application tag immediately after the matching envelope.
    builder.add_module_data("bad_tag", data, &[]).unwrap();

    // A well-framed application with the same scope and valid member hashes
    // still has to match the receiver's own nullary protocol declaration.
    let mut wrong_arity = receiver.clone();
    wrong_arity.types[0].protocols[0]
        .application
        .as_mut()
        .unwrap()
        .arguments
        .push(TypeRef::Concrete(TypeId::INT));
    builder.add_module("bad_arity", &wrong_arity, &[]).unwrap();
    builder.add_module("receiver", &receiver, &[]).unwrap();

    let archive = builder.finish();
    let batch = archive.begin_member_batch(0).unwrap();
    for (index, expected) in [
        (1, "invalid protocol application presence tag"),
        (
            2,
            "applied implementation lacks its declared protocol arguments",
        ),
    ] {
        let ordinary = archive.load_module_by_index(index).unwrap_err();
        let projected = batch.load_module_by_index(index).unwrap_err();
        assert!(ordinary.to_string().contains(expected), "{ordinary}");
        assert_eq!(projected.to_string(), ordinary.to_string());
        assert!(archive.begin_member_batch(index).is_err());
    }
    let valid = batch.load_module_by_index(3).unwrap();
    assert_eq!(sharing(&batch.into_first(), &valid), [true, true]);
}

fn repeated_image() -> VbcModule {
    let mut module = image("linked", "api", 7, false);
    let mut next = module.types[1].clone();
    next.id = TypeId(TypeId::FIRST_USER + 2);
    next.protocols[0].application.as_mut().unwrap().scope = [8; 32];
    let mut row = next.protocols[0].clone();
    row.application.as_mut().unwrap().scope = [9; 32];
    next.protocols.push(row);
    module.types.push(next);
    module
}

fn protocol_source(row: &ProtocolImpl) -> &Source {
    row.source_implementation.as_ref().unwrap()
}

#[test]
fn executable_reuses_syntax_only_within_one_image_and_preserves_each_application() {
    use verum_vbc::{interpreter::InterpreterImage, serialize::serialize_interpreter_cache};

    let mut module = repeated_image();
    let mut different = module.types[2].protocols[1].clone();
    different.source_implementation = Some(implementation(
        "extensionX",
        "implement Visitor for Packet {}",
    ));
    let first = protocol_source(&module.types[1].protocols[0])
        .encode_for_replay()
        .unwrap();
    let changed = protocol_source(&different).encode_for_replay().unwrap();
    assert_eq!(first.len(), changed.len());
    assert_ne!(first, changed);
    // Alternate equal-length envelopes, including a repeat of the first source.
    module.types[2].protocols.push(different.clone());
    module.types[2].protocols.push(different);
    let original_row = module.types[2].protocols[0].clone();
    module.types[2].protocols.push(original_row);
    let bytes = serialize_interpreter_cache(&mut module).unwrap();
    let a = InterpreterImage::decode_cache(&bytes).unwrap();
    let b = InterpreterImage::decode_cache(&bytes).unwrap();
    let original = protocol_source(&a.module().types[1].protocols[0]);
    let rows = &a.module().types[2].protocols;
    assert_eq!(rows, &module.types[2].protocols);
    let shared = |x: &Source, y: &Source| {
        std::ptr::eq(x.declaration_ref().unwrap(), y.declaration_ref().unwrap())
    };
    assert!(shared(original, protocol_source(&rows[0])));
    assert!(shared(original, protocol_source(&rows[1])));
    assert!(!shared(original, protocol_source(&rows[2])));
    assert!(shared(protocol_source(&rows[2]), protocol_source(&rows[3])));
    assert!(shared(original, protocol_source(&rows[4])));
    assert_eq!(protocol_source(&rows[2]).origin_module(), "extensionX");
    assert!(!shared(
        original,
        protocol_source(&b.module().types[1].protocols[0])
    ));
    for (row, scope) in rows.iter().zip([8, 9, 9, 9, 8]) {
        assert_eq!(row.application.as_ref().unwrap().scope, [scope; 32]);
    }
}

#[test]
fn repeated_executable_implementation_still_checks_envelope_and_local_operands() {
    use verum_vbc::{
        interpreter::InterpreterImage, serialize::serialize_interpreter_cache, types::TypeRef,
    };

    let mut module = repeated_image();
    let envelope = protocol_source(&module.types[1].protocols[0])
        .encode_for_replay()
        .unwrap();
    let wire = serialize_interpreter_cache(&mut module).unwrap();
    let at = wire
        .windows(envelope.len())
        .enumerate()
        .filter(|(_, row)| *row == envelope.as_slice())
        .nth(1)
        .unwrap()
        .0;
    let application = at + envelope.len();
    assert_eq!(wire[application], 1);

    let rejects = |bytes: &[u8], expected: &str| {
        let error = InterpreterImage::decode_cache(bytes)
            .err()
            .expect("invalid image");
        assert!(error.to_string().contains(expected), "{error}");
    };
    for (position, expected) in [
        (at + 8, "source implementation owner is not UTF-8"),
        (
            at + 8 + "extensions".len() + 7,
            "declaration length exceeds remaining bytes",
        ),
        (application, "invalid protocol application presence tag"),
    ] {
        let mut changed = wire.clone();
        changed[position] = u8::MAX;
        rejects(&changed, expected);
    }

    // Valid envelope and fresh module hashes, but the new row cannot
    // inherit the arity of the earlier application.
    module.types[2].protocols[0]
        .application
        .as_mut()
        .unwrap()
        .arguments
        .push(TypeRef::Concrete(TypeId::INT));
    let invalid = serialize_interpreter_cache(&mut module).unwrap();
    rejects(
        &invalid,
        "applied implementation lacks its declared protocol arguments",
    );
}
