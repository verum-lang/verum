//! Byte sharing must preserve the identity of every serialized declaration.
#![cfg(feature = "compression")]

use std::io::Cursor;
use verum_common::List;
use verum_vbc::archive::{ArchiveBuilder, ArchiveFlags, VbcArchive, read_archive, write_archive};
use verum_vbc::module::VbcModule;

fn repeated() -> VbcArchive {
    let mut builder = ArchiveBuilder::stdlib().with_compression();
    for index in 0..7 {
        let name = format!("owner{index}");
        let mut module = VbcModule::new(name.clone());
        for n in 0u32..256 {
            module.intern_string(&blake3::hash(&n.to_le_bytes()).to_hex());
        }
        module.intern_string(&name);
        let deps: &[&str] = if index == 0 { &[] } else { &["owner0"] };
        builder.add_module(&name, &module, deps).unwrap();
    }
    builder.finish()
}

fn encode(a: &VbcArchive) -> List<u8> {
    let len = a.header.index_offset + a.header.index_size;
    let mut bytes = List::from_elem(0u8, len as usize);
    let mut cursor = Cursor::new(bytes.as_mut_slice());
    write_archive(a, &mut cursor).unwrap();
    assert_eq!(cursor.position(), len);
    bytes
}

#[test]
fn shared_members_keep_order_dependencies_and_verified_vbc_bytes() {
    let original = repeated();
    assert_eq!(original.header.version_minor, 0);
    let mut packed = read_archive(Cursor::new(encode(&original).as_slice())).unwrap();
    assert!(packed.compact().unwrap());
    assert!(!packed.compact().unwrap());
    assert!(packed.header.flags.contains(ArchiveFlags::SHARED_BASE));
    assert_eq!(packed.header.version_minor, 2);
    assert!(packed.header.index_offset < original.header.index_offset);
    let mut packed = read_archive(Cursor::new(encode(&packed).as_slice())).unwrap();
    for i in [6, 0, 3, 5, 1, 4, 2] {
        assert_eq!(packed.index[i].name, original.index[i].name);
        assert_eq!(packed.index[i].dependencies, original.index[i].dependencies);
        assert_eq!(packed.index[i].content_hash, original.index[i].content_hash);
        assert!(packed.member_bytes(i).unwrap() == original.member_bytes(i).unwrap());
        packed.load_module_by_index(i).unwrap();
    }
    assert!(packed.member_bytes(7).is_err());
    // These members only contain short literals valid in both page formats.
    packed.header.version_minor = 1;
    let legacy = read_archive(Cursor::new(encode(&packed).as_slice())).unwrap();
    for i in 0..legacy.index.len() {
        assert!(legacy.member_bytes(i).unwrap() == original.member_bytes(i).unwrap());
    }
    let mut empty = ArchiveBuilder::new().with_compression().finish();
    assert!(!empty.compact().unwrap());
    assert_eq!(empty.header.version_minor, 0);
}

#[test]
fn shifted_external_names_reconstruct_exact_local_ids_only_in_delta_pages() {
    use verum_vbc::module::{FunctionId, XMOD_CALL_ID_BAND_BASE};

    let mut builder = ArchiveBuilder::stdlib().with_compression();
    for owner in 0..5 {
        let name = format!("owner{owner}");
        let mut module = VbcModule::new(name.clone());
        module.intern_string(&"x".repeat(1 + owner * 37));
        for n in 0u32..1024 {
            let id = module.intern_string(&blake3::hash(&n.to_le_bytes()).to_hex());
            module
                .external_function_names
                .push((FunctionId(XMOD_CALL_ID_BAND_BASE + n), id));
        }
        builder.add_module(&name, &module, &[]).unwrap();
    }
    let original = builder.finish();
    let mut packed = original.clone();
    assert!(packed.compact().unwrap());
    let mut packed = read_archive(Cursor::new(encode(&packed).as_slice())).unwrap();
    for i in 0..packed.index.len() {
        assert!(packed.member_bytes(i).unwrap() == original.member_bytes(i).unwrap());
        let before = original.inspect_module_by_index(i).unwrap();
        let after = packed.inspect_module_by_index(i).unwrap();
        assert_eq!(
            before.external_function_names,
            after.external_function_names
        );
    }
    packed.header.version_minor = 1;
    for (i, data) in packed.module_data.iter().enumerate() {
        if data[0] != 0 {
            let err = packed.member_bytes(i).unwrap_err();
            assert!(err.to_string().contains("invalid delta literal"), "{err}");
        }
    }
}

#[test]
fn shared_frames_require_their_storage_version_and_compression_flag() {
    let mut a = repeated();
    assert!(a.compact().unwrap());
    let mut encoded = encode(&a);
    encoded[6] = 0;
    assert!(read_archive(Cursor::new(encoded.as_slice())).is_err());
    encoded[6] = 3;
    assert!(read_archive(Cursor::new(encoded.as_slice())).is_err());
    encoded[6] = 1;
    encoded[8] &= !(ArchiveFlags::COMPRESSED.bits() as u8);
    assert!(read_archive(Cursor::new(encoded.as_slice())).is_err());
    encoded[8] |= ArchiveFlags::COMPRESSED.bits() as u8;
    encoded[9] = 0;
    assert!(read_archive(Cursor::new(encoded.as_slice())).is_err());
}

fn sign(bytes: &mut [u8]) {
    let n = bytes.len() - 32;
    let fingerprint = blake3::hash(&bytes[..n]);
    bytes[n..].copy_from_slice(fingerprint.as_bytes());
}

fn shared_group(a: &VbcArchive) -> (usize, usize, usize) {
    let follower = a.module_data.iter().position(|b| b[0] == 2).unwrap();
    let page =
        u32::from_le_bytes(a.module_data[follower].as_slice()[1..5].try_into().unwrap()) as usize;
    assert_eq!(a.module_data[page][0], 1);
    let base =
        u32::from_le_bytes(a.module_data[page].as_slice()[1..5].try_into().unwrap()) as usize;
    assert_eq!(a.module_data[base][0], 0);
    (base, page, follower)
}

#[test]
fn embedded_shared_frames_stay_borrowed_until_explicit_mutation() {
    let mut packed = repeated();
    assert!(packed.compact().unwrap());
    let (base, page, follower) = shared_group(&packed);
    let bytes: &'static [u8] = encode(&packed).as_slice().to_vec().leak();
    let mut embedded = verum_vbc::archive::read_embedded_archive(bytes).unwrap();
    assert_eq!(
        embedded.member_bytes(follower).unwrap(),
        packed.member_bytes(follower).unwrap()
    );
    for index in [base, page, follower] {
        let entry = &packed.index[index];
        let start = entry.data_offset as usize;
        let end = start + entry.data_size as usize;
        assert!(std::ptr::eq(
            embedded.get_module_data(index).unwrap(),
            &bytes[start..end]
        ));
    }
    embedded.module_data[page][10] ^= 1;
    assert!(embedded.member_bytes(follower).is_err());
    embedded.module_data[page][10] ^= 1;
    assert!(embedded.member_bytes(follower).is_ok());
}

#[test]
fn cold_failures_do_not_poison_parallel_reads_of_shared_pages() {
    let original = repeated();
    let mut packed = original.clone();
    assert!(packed.compact().unwrap());
    let (base, page, follower) = shared_group(&packed);
    let other = packed
        .module_data
        .iter()
        .enumerate()
        .find_map(|(i, data)| (i != page && data[0] == 1).then_some(i))
        .unwrap();

    // An extra reference points to a real page from outside its declared
    // rows. Its first access must neither publish an error nor admit that row.
    let outside = packed.index.len();
    let reference = packed.module_data[follower].clone();
    packed.module_data.push(reference);
    packed.index.push(packed.index[follower].clone());
    let reject_outside = |archive: &VbcArchive| {
        let error = archive.member_bytes(outside).unwrap_err();
        assert!(
            error.to_string().contains("invalid page membership"),
            "{error}"
        );
    };
    reject_outside(&packed);

    // The frame owner stays put while the public index is corrected.
    packed.index[base].content_hash ^= 1;
    assert!(packed.member_bytes(follower).is_err());
    packed.index[base].content_hash ^= 1;

    let start = std::sync::Barrier::new(4);
    let (packed, original, start) = (&packed, &original, &start);
    std::thread::scope(|scope| {
        for index in [page, follower, other, follower] {
            scope.spawn(move || {
                start.wait();
                assert_eq!(
                    packed.member_bytes(index).unwrap(),
                    original.member_bytes(index).unwrap()
                );
            });
        }
    });
    reject_outside(packed);
}

#[test]
fn corrupt_references_and_resealed_page_headers_fail_closed() {
    let mut a = repeated();
    assert!(a.compact().unwrap());
    let (base, page, follower) = shared_group(&a);
    for id in [follower, base, usize::MAX] {
        let saved = a.module_data[follower].clone();
        a.module_data[follower].as_mut_slice()[1..].copy_from_slice(&(id as u32).to_le_bytes());
        assert!(a.member_bytes(follower).is_err());
        assert!(a.member_bytes(page).is_err());
        a.module_data[follower] = saved;
    }
    for (offset, value) in [
        (1, page as u32),
        (1, follower as u32),
        (1, u32::MAX),
        (5, 0),
        (5, 257),
        (9, u32::MAX),
        (13, 0),
        (13, u32::MAX),
    ] {
        let saved = a.module_data[page].clone();
        a.module_data[page].as_mut_slice()[offset..offset + 4]
            .copy_from_slice(&value.to_le_bytes());
        sign(&mut a.module_data[page]);
        assert!(a.member_bytes(follower).is_err());
        a.module_data[page] = saved;
    }
    let saved = a.module_data[page].clone();
    a.module_data[page][10] ^= 1;
    assert!(a.member_bytes(follower).is_err());
    a.module_data[page] = saved;
    a.index[follower].content_hash ^= 1;
    assert!(a.member_bytes(follower).is_err());
    a.index[follower].content_hash ^= 1;
    a.index[base].content_hash ^= 1;
    assert!(a.member_bytes(follower).is_err());
    a.index[base].content_hash ^= 1;
    a.module_data[base].as_mut_slice()[1..5].copy_from_slice(&1_000_000_000u32.to_le_bytes());
    assert!(a.member_bytes(follower).is_err());
    assert!(a.member_bytes(base).is_err());
}

// Establish that the mutation alone makes a fresh reader reject the member.
// The caller should never need to clear the cache explicitly.
fn assert_shared_rejection(a: &VbcArchive, index: usize) {
    let cold = read_archive(Cursor::new(encode(a).as_slice())).unwrap();
    assert!(
        cold.member_bytes(index).is_err(),
        "cold reader accepted member {index}"
    );
    assert!(
        a.member_bytes(index).is_err(),
        "warm reader accepted member {index}"
    );
}

#[test]
fn warmed_frames_keep_the_original_serde_layout_and_clone_isolation() {
    let mut a = repeated();
    assert!(a.compact().unwrap());
    let (base, _, follower) = shared_group(&a);
    // Before cache ownership moved to the frames, the serialized fields
    // were exactly the header, index, and an array of encoded byte arrays.
    let original = bincode::serialize(&(&a.header, &a.index, a.module_data.as_slice())).unwrap();
    let expected = a.member_bytes(follower).unwrap().into_owned();
    assert_eq!(bincode::serialize(&a).unwrap(), original);
    let mut restored: VbcArchive = bincode::deserialize(&original).unwrap();
    let snapshot = a.clone();
    assert_eq!(
        restored.member_bytes(follower).unwrap().as_ref(),
        expected.as_slice()
    );
    // Moving warmed frames between archives must move their cache along
    // with them and still enforce the destination index.
    restored.index[base].content_hash ^= 1;
    std::mem::swap(&mut a.module_data, &mut restored.module_data);
    assert!(restored.member_bytes(follower).is_err());
    a.module_data[base][5] ^= 1;
    assert!(a.member_bytes(follower).is_err());
    assert_eq!(
        snapshot.member_bytes(follower).unwrap().as_ref(),
        expected.as_slice()
    );
}

#[test]
fn a_cached_base_is_rechecked_for_another_page_and_after_recovery() {
    let mut a = repeated();
    assert!(a.compact().unwrap());
    let (base, page, follower) = shared_group(&a);
    let other = a
        .module_data
        .iter()
        .enumerate()
        .find_map(|(i, data)| {
            (i != page && data[0] == 1 && data.as_slice()[1..5] == (base as u32).to_le_bytes())
                .then_some(i)
        })
        .expect("a second page referencing the same base");
    let original = a.member_bytes(follower).unwrap().into_owned();

    // Exercise both a cold page using a warm base and a warm page.
    a.index[base].content_hash ^= 1;
    assert_shared_rejection(&a, other);
    assert_shared_rejection(&a, follower);
    a.index[base].content_hash ^= 1;
    assert_eq!(
        a.member_bytes(follower).unwrap().as_ref(),
        original.as_slice()
    );

    // Same address, size and index hash. Only the frame payload has changed.
    a.module_data[base][5] ^= 1;
    assert_shared_rejection(&a, follower);
    a.module_data[base][5] ^= 1;
    assert_eq!(
        a.member_bytes(follower).unwrap().as_ref(),
        original.as_slice()
    );
    a.load_module_by_index(other).unwrap();
}

#[test]
fn a_cached_page_still_checks_its_payload_and_all_follower_references() {
    let mut a = repeated();
    assert!(a.compact().unwrap());
    let (_, page, follower) = shared_group(&a);
    let original = a.member_bytes(follower).unwrap().into_owned();
    let count =
        u32::from_le_bytes(a.module_data[page].as_slice()[5..9].try_into().unwrap()) as usize;
    let payload = 9 + 8 * count;

    // Keep the old trailer while changing the compressed bytes in place.
    a.module_data[page][payload] ^= 1;
    assert_shared_rejection(&a, follower);
    sign(&mut a.module_data[page]);
    assert_shared_rejection(&a, follower);
    a.module_data[page][payload] ^= 1;
    sign(&mut a.module_data[page]);
    assert_eq!(
        a.member_bytes(follower).unwrap().as_ref(),
        original.as_slice()
    );

    // The reference lives outside the signed page. Reading the owner must
    // still validate the follower even when the owner bytes are identical.
    a.module_data[follower].as_mut_slice()[1..5].copy_from_slice(&(follower as u32).to_le_bytes());
    assert_shared_rejection(&a, page);
    a.module_data[follower].as_mut_slice()[1..5].copy_from_slice(&(page as u32).to_le_bytes());
    a.load_module_by_index(page).unwrap();
}

#[test]
fn resealed_patches_cannot_expand_past_a_member_or_escape_the_base() {
    let mut a = repeated();
    assert!(a.compact().unwrap());
    let i = a.module_data.iter().position(|b| b[0] == 1).unwrap();
    let original = a.module_data[i].clone();
    let count = u32::from_le_bytes(original.as_slice()[5..9].try_into().unwrap()) as usize;
    let start = 9 + 8 * count;
    let end =
        u32::from_le_bytes(original.as_slice()[start - 4..start].try_into().unwrap()) as usize;
    let first = u32::from_le_bytes(original.as_slice()[13..17].try_into().unwrap()) as usize;
    let patches =
        zstd::bulk::decompress(&original.as_slice()[start..original.len() - 32], end).unwrap();
    for prefix in [
        &[0x80u8, 0][..],
        // A delta needs a seed and at least one predicted byte.
        &[0x80, 0x80, 0x80, 0x80, 8],
        &[0x88, 0x80, 0x80, 0x80, 8],
        &[0xff, 0xff, 0xff, 0xff, 15],
        &[0xff, 0xff, 0xff, 0xff, 0x7f],
        &[0, 0, 1, 0],
        &[0, 0xff, 0xff, 0xff, 0xff, 15, 16, 0],
        &[0, 0, 0xff, 0xff, 0xff, 0xff, 15, 0],
    ] {
        let mut body = patches.clone();
        assert!(prefix.len() <= first);
        body[..prefix.len()].copy_from_slice(prefix);
        let page = &mut a.module_data[i];
        page.truncate(start);
        page.extend_from_slice(&zstd::bulk::compress(&body, 1).unwrap());
        page.extend_from_slice(&[0; 32]);
        sign(page);
        assert!(a.member_bytes(i).is_err());
    }
}
