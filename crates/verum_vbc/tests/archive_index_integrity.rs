use std::io::{Cursor, ErrorKind};

use verum_common::List;
use verum_vbc::archive::{
    ArchiveBuilder, VbcArchive, read_archive, read_embedded_archive, write_archive,
};
use verum_vbc::module::VbcModule;

fn library() -> VbcArchive {
    let mut builder = ArchiveBuilder::new();
    let module = VbcModule::new("unit".into());
    builder.add_module("α", &module, &[]).unwrap();
    builder.add_module("β", &module, &["α"]).unwrap();
    builder.finish()
}

fn encode(archive: &VbcArchive) -> Vec<u8> {
    let mut bytes = Vec::new();
    write_archive(archive, &mut bytes).unwrap();
    bytes
}

fn assert_refused(bytes: Vec<u8>, reason: &str) {
    let error = read_archive(Cursor::new(&bytes)).expect_err("invalid index accepted");
    let embedded = read_embedded_archive(bytes.leak()).expect_err("invalid embedded index accepted");
    assert_eq!(embedded.kind(), error.kind());
    assert_eq!(embedded.to_string(), error.to_string());
    assert_eq!(error.kind(), ErrorKind::InvalidData);
    assert!(error.to_string().contains(reason), "{error}");
}

#[test]
fn embedded_reads_borrow_exact_ranges_and_mutation_detaches_from_the_image() {
    let original = library();
    let bytes: &'static [u8] = encode(&original).leak();
    let embedded = read_embedded_archive(bytes).unwrap();
    assert_eq!(embedded.module_data.len(), original.index.len());
    assert_eq!(encode(&embedded), bytes);
    let wire = bincode::serialize(&embedded).unwrap();
    assert_eq!(wire, bincode::serialize(&original).unwrap());
    let restored: VbcArchive = bincode::deserialize(&wire).unwrap();
    assert_eq!(encode(&restored), bytes);
    for (i, entry) in original.index.iter().enumerate() {
        let start = entry.data_offset as usize;
        let end = start + entry.data_size as usize;
        embedded.load_module_by_index(i).unwrap();
        assert!(std::ptr::eq(embedded.get_module_data(i).unwrap(), &bytes[start..end]));
    }
    assert!(embedded.get_module_data(usize::MAX).is_none());
    let mut copy = embedded.clone();
    copy.module_data[0][0] ^= 1;
    assert!(copy.load_module_by_index(0).is_err());
    copy.load_module_by_index(1).unwrap();
    embedded.load_module_by_index(0).unwrap();
    assert_eq!(encode(&embedded), bytes);
}

#[test]
fn unicode_module_names_and_indexed_dependencies_roundtrip() {
    let decoded = read_archive(Cursor::new(encode(&library()))).unwrap();
    assert_eq!(decoded.module_names_ordered(), ["α", "β"]);
    assert_eq!(decoded.index[1].dependencies, [0]);
}

#[test]
fn module_hash_binds_each_payload_to_its_index_entry() {
    for builder in [
        ArchiveBuilder::new(),
        ArchiveBuilder::new().with_compression(),
    ] {
        let mut builder = builder;
        for name in ["first", "other"] {
            builder
                .add_module(name, &VbcModule::new(name.into()), &[])
                .unwrap();
        }
        let mut archive = read_archive(Cursor::new(encode(&builder.finish()))).unwrap();
        archive.load_module("first").unwrap();
        archive.load_module_by_index(1).unwrap();
        assert_ne!(archive.index[0].content_hash, archive.index[1].content_hash);

        // Both payloads decode independently. Swapping them must still fail.
        archive.module_data.swap(0, 1);
        let error = archive.load_module("first").unwrap_err().to_string();
        assert!(
            error.contains("hash mismatch") && error.contains("first"),
            "{error}"
        );
        archive.module_data.swap(0, 1);
        archive.index[1].content_hash ^= 1;
        let error = archive.load_module_by_index(1).unwrap_err().to_string();
        assert!(
            error.contains("hash mismatch") && error.contains("other"),
            "{error}"
        );
        archive.load_module_by_index(0).unwrap();
    }
}

#[cfg(feature = "compression")]
#[test]
fn compressed_members_enforce_both_size_limits_and_allow_plain_payloads() {
    use verum_vbc::archive::{compress_data, decompress_data};

    let data: List<u8> = std::iter::repeat_n(7, 8192).collect();
    let mut frame = compress_data(&data, 1).unwrap();
    assert!(frame.len() < data.len());
    assert_eq!(decompress_data(&frame).unwrap(), data.as_slice());
    for size in [1u32, 8193, u32::MAX - 1] {
        frame[..4].copy_from_slice(&size.to_le_bytes());
        assert_eq!(
            decompress_data(&frame).unwrap_err().kind(),
            ErrorKind::InvalidData
        );
    }
    let plain = compress_data(b"x", 1).unwrap();
    assert_eq!(&plain[..4], &u32::MAX.to_le_bytes());
    assert_eq!(decompress_data(&plain).unwrap(), b"x");
}

#[test]
fn an_index_can_refer_to_a_module_later_in_the_archive() {
    let mut archive = library();
    archive.index[1].dependencies.clear();
    archive.index[0].dependencies.push(1);
    let decoded = read_archive(Cursor::new(encode(&archive))).unwrap();
    assert_eq!(decoded.module_names_ordered(), ["β", "α"]);
}

#[test]
fn two_entries_cannot_claim_the_same_module() {
    let mut archive = library();
    archive.index[1].name = archive.index[0].name.clone();
    assert_refused(encode(&archive), "duplicate module");
}

#[test]
fn invalid_utf8_does_not_decode_as_a_different_module() {
    let archive = library();
    let mut bytes = encode(&archive);
    let first_name_start = archive.header.index_offset as usize + size_of::<u32>();
    bytes[first_name_start] = 0xff;
    assert_refused(bytes, "UTF-8");
}

#[test]
fn dependency_must_identify_an_entry_in_the_same_archive() {
    let mut archive = library();
    archive.index[1].dependencies[0] = archive.header.module_count;
    assert_refused(encode(&archive), "dependency index");
}

#[test]
fn declared_index_extent_covers_the_writer_bytes_and_legacy_zero_is_readable() {
    let archive = library();
    let bytes = encode(&archive);
    let extent = bytes.len() as u64 - archive.header.index_offset;
    assert_eq!(archive.header.index_size, extent);
    assert_eq!(
        u64::from_le_bytes(bytes[24..32].try_into().unwrap()),
        extent
    );
    let mut legacy = bytes.clone();
    legacy[24..32].fill(0);
    assert_eq!(read_archive(Cursor::new(legacy)).unwrap().index.len(), 2);
    let mut short = bytes.clone();
    short[24..32].copy_from_slice(&(extent - 1).to_le_bytes());
    assert_refused(short, "index size");
    let mut trailing = bytes;
    trailing[24..32].fill(0);
    trailing.push(0);
    assert_refused(trailing, "extra bytes");
}

#[test]
fn module_payloads_cannot_read_the_header_or_index() {
    let mut archive = library();
    archive.index[0].data_offset = 0;
    assert_refused(encode(&archive), "payload section");
    archive.index[0].data_offset = archive.header.index_offset;
    assert_refused(encode(&archive), "payload section");
}

#[test]
fn empty_archives_from_the_unfinished_v1_constructor_still_open() {
    let mut empty = encode(&VbcArchive::new());
    assert_eq!(u64::from_le_bytes(empty[16..24].try_into().unwrap()), 32);
    empty[16..24].fill(0);
    assert!(read_archive(Cursor::new(empty)).unwrap().index.is_empty());
}
