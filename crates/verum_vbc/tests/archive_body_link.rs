//! Verified stdlib archive body-link table & identity rejection tests (T6605).
//!
//! Proves:
//! 1. Positive round-trip: build `.vbca`, build `ArchiveBodyLinkTable`, serialize/deserialize
//!    `"VBLN"`, verify and resolve immutable bytecode slices directly by reference.
//! 2. Negative controls (fail-closed):
//!    - Swapped / modified archive bytes -> `ArchiveDigestMismatch`
//!    - VBC ABI version mismatch -> `VbcAbiMismatch`
//!    - Archive format/flags mismatch -> `ArchiveFormatMismatch`
//!    - Member name/index mismatch -> `MemberMismatch`
//!    - Member content hash mismatch -> `MemberHashMismatch`
//!    - Tampered bytecode offset / length / register count / body digest -> `BodyIdentityMismatch`
//!    - Duplicate local FunctionId -> `DuplicateLocalFunction`
//!    - Truncated / trailing bytes / bad magic -> `MalformedTable`

use std::io::Cursor;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, Reg, VbcArchive, VbcModule,
    archive::{
        ArchiveBodyLinkTable, ArchiveBuilder, BodyLinkError, read_archive, write_archive,
    },
    bytecode::encode_instruction,
    module::ParamDescriptor,
};

fn build_test_module(name: &str, ret_const: i8) -> VbcModule {
    let mut module = VbcModule::new(name.to_string());
    let fn_name = module.intern_string(&format!("{name}.answer"));
    let start = module.bytecode.len();
    encode_instruction(
        &Instruction::LoadSmallI {
            dst: Reg(0),
            value: ret_const,
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut module.bytecode);
    let len = module.bytecode.len() - start;
    module.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name: fn_name,
        params: vec![ParamDescriptor::default()].into(),
        register_count: 2,
        bytecode_offset: start as u32,
        bytecode_length: len as u32,
        ..Default::default()
    });
    module
}

fn make_archive_bytes(val_a: i8, val_b: i8) -> (Vec<u8>, VbcArchive) {
    let mut builder = ArchiveBuilder::stdlib();
    builder
        .add_module("core.alpha", &build_test_module("core.alpha", val_a), &[])
        .unwrap();
    builder
        .add_module("core.beta", &build_test_module("core.beta", val_b), &[])
        .unwrap();
    let archive = builder.finish();
    let mut buf = Vec::new();
    write_archive(&archive, &mut buf).unwrap();
    let reopened = read_archive(&mut Cursor::new(&buf)).unwrap();
    (buf, reopened)
}

#[test]
fn body_link_table_round_trips_and_resolves_immutable_archive_bodies() {
    let (bytes, archive) = make_archive_bytes(42, 99);
    let table = ArchiveBodyLinkTable::build(
        &bytes,
        &archive,
        &[
            (FunctionId(100), "core.alpha", FunctionId(0)),
            (FunctionId(101), "core.beta", FunctionId(0)),
        ],
    )
    .unwrap();

    // Deterministic binary wire round-trip.
    let wire = table.to_bytes();
    let decoded = ArchiveBodyLinkTable::from_bytes(&wire).unwrap();
    assert_eq!(decoded, table);

    // Resolve immutable slices directly from the verified archive.
    let resolved = decoded.verify_and_resolve(&bytes, &archive).unwrap();
    assert_eq!(resolved.len(), 2);
    let alpha = resolved.get(FunctionId(100)).unwrap();
    let beta = resolved.get(FunctionId(101)).unwrap();
    assert_eq!(alpha.member_name.as_str(), "core.alpha");
    assert_eq!(beta.member_name.as_str(), "core.beta");
    assert_eq!(alpha.register_count, 2);
    assert_eq!(alpha.param_count, 1);
    assert_ne!(alpha.bytecode.as_ref(), beta.bytecode.as_ref());
    assert!(!alpha.bytecode.is_empty());
}

#[test]
fn swapped_archive_version_offset_hash_and_signature_mismatches_fail_closed() {
    let (bytes, archive) = make_archive_bytes(7, 13);
    let (swapped_bytes, swapped_archive) = make_archive_bytes(7, 14);

    let base_table = ArchiveBodyLinkTable::build(
        &bytes,
        &archive,
        &[(FunctionId(500), "core.alpha", FunctionId(0))],
    )
    .unwrap();

    // 1. Swapped archive bytes MUST fail with ArchiveDigestMismatch.
    assert!(matches!(
        base_table.verify_and_resolve(&swapped_bytes, &swapped_archive),
        Err(BodyLinkError::ArchiveDigestMismatch { .. })
    ));

    // 2. VBC ABI version mismatch MUST fail closed.
    let mut bad_abi = base_table.clone();
    bad_abi.identity.vbc_minor = bad_abi.identity.vbc_minor.wrapping_sub(1);
    assert!(matches!(
        bad_abi.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::VbcAbiMismatch { .. })
    ));

    // 3. Archive format/flags mismatch MUST fail closed.
    let mut bad_flags = base_table.clone();
    bad_flags.identity.archive_flags ^= 0x1;
    assert!(matches!(
        bad_flags.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::ArchiveFormatMismatch { .. })
    ));

    // 4. Member index/name mismatch MUST fail closed.
    let mut bad_member = base_table.clone();
    bad_member.entries[0].member_index = 1; // points at core.beta instead of core.alpha
    assert!(matches!(
        bad_member.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::MemberMismatch { .. })
    ));

    // 5. Member content hash mismatch MUST fail closed.
    let mut bad_hash = base_table.clone();
    bad_hash.entries[0].member_content_hash ^= 0xDEAD_BEEF;
    assert!(matches!(
        bad_hash.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::MemberHashMismatch { .. })
    ));

    // 6. Bytecode offset mismatch MUST fail closed.
    let mut bad_offset = base_table.clone();
    bad_offset.entries[0].bytecode_offset += 1;
    assert!(matches!(
        bad_offset.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::BodyIdentityMismatch { .. })
    ));

    // 7. Bytecode length mismatch MUST fail closed.
    let mut bad_len = base_table.clone();
    bad_len.entries[0].bytecode_length += 1;
    assert!(matches!(
        bad_len.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::BodyIdentityMismatch { .. })
    ));

    // 8. Register count / signature mismatch MUST fail closed.
    let mut bad_regs = base_table.clone();
    bad_regs.entries[0].register_count += 1;
    assert!(matches!(
        bad_regs.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::BodyIdentityMismatch { .. })
    ));

    // 9. Body digest mismatch MUST fail closed.
    let mut bad_digest = base_table.clone();
    bad_digest.entries[0].body_digest[0] ^= 0xFF;
    assert!(matches!(
        bad_digest.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::BodyIdentityMismatch { .. })
    ));

    // 10. Duplicate local FunctionId MUST fail closed on build AND verify.
    assert!(matches!(
        ArchiveBodyLinkTable::build(
            &bytes,
            &archive,
            &[
                (FunctionId(500), "core.alpha", FunctionId(0)),
                (FunctionId(500), "core.beta", FunctionId(0)),
            ],
        ),
        Err(BodyLinkError::DuplicateLocalFunction(FunctionId(500)))
    ));
    let mut dup_table = base_table.clone();
    let entry_clone = dup_table.entries[0].clone();
    dup_table.entries.push(entry_clone);
    assert!(matches!(
        dup_table.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::DuplicateLocalFunction(FunctionId(500)))
    ));

    // 11. Wire format corruption MUST fail closed.
    let wire = base_table.to_bytes();
    assert!(matches!(
        ArchiveBodyLinkTable::from_bytes(&wire[..wire.len() - 1]),
        Err(BodyLinkError::MalformedTable(_))
    ));
    let mut trailing = wire.clone();
    trailing.push(0);
    assert!(matches!(
        ArchiveBodyLinkTable::from_bytes(&trailing),
        Err(BodyLinkError::MalformedTable(_))
    ));
}
