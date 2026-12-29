//! A compressed bytecode header must fit entirely inside its own section.

use verum_vbc::deserialize::deserialize_module;
use verum_vbc::format::CompressionAlgorithm;
use verum_vbc::serialize::serialize_module;
use verum_vbc::{VbcError, VbcModule};

// Fixed wire offsets in VbcHeader. Move only the bytecode section to EOF so
// a short header can be tested both with and without bytes after the section.
const BYTECODE_OFFSET: usize = 0x30;
const BYTECODE_SIZE: usize = 0x34;

#[test]
fn truncated_lengths_cannot_borrow_adjacent_bytes() {
    let module = VbcModule::new("short_header".into());
    let mut wire = serialize_module(&module).unwrap();
    let start = wire.len();
    wire[BYTECODE_OFFSET..BYTECODE_SIZE].copy_from_slice(&(start as u32).to_le_bytes());
    for algorithm in [CompressionAlgorithm::Lz4, CompressionAlgorithm::Zstd] {
        for size in 1_u32..=4 {
            for tail in [&[][..], &[0; 4], &[0xff; 4]] {
                wire.truncate(start);
                wire[BYTECODE_SIZE..BYTECODE_SIZE + 4].copy_from_slice(&size.to_le_bytes());
                wire.push(algorithm as u8);
                wire.resize(start + size as usize, 0);
                wire.extend_from_slice(tail);
                assert!(
                    matches!(
                        deserialize_module(&wire),
                        Err(VbcError::UnexpectedEof { offset, expected: 4 }) if offset == start + 1
                    ),
                    "{algorithm:?}, size {size}, tail {tail:?}"
                );
            }
        }
    }
}

#[test]
fn complete_length_still_checks_the_resource_limit() {
    let mut module = VbcModule::new("limit".into());
    module.bytecode.extend_from_slice(&u32::MAX.to_le_bytes());
    let mut wire = serialize_module(&module).unwrap();
    let start = deserialize_module(&wire).unwrap().header.bytecode_offset as usize;
    for algorithm in [CompressionAlgorithm::Lz4, CompressionAlgorithm::Zstd] {
        wire[start] = algorithm as u8;
        assert!(matches!(
            deserialize_module(&wire),
            Err(VbcError::TableTooLarge {
                field: "uncompressed_bytecode_size",
                count: u32::MAX,
                ..
            })
        ));
    }
}

#[test]
fn raw_bytecode_keeps_the_exact_payload() {
    let mut module = VbcModule::new("raw".into());
    for length in 0..=5 {
        module.bytecode.resize(length, 0xab);
        let wire = serialize_module(&module).unwrap();
        assert_eq!(deserialize_module(&wire).unwrap().bytecode, module.bytecode);
    }
}

#[cfg(feature = "compression")]
#[test]
fn complete_sections_roundtrip_with_both_codecs() {
    use verum_vbc::compression::CompressionOptions;
    use verum_vbc::serialize::serialize_module_compressed;

    let mut module = VbcModule::new("compressed".into());
    module.bytecode.resize(4096, 0xab);
    for options in [CompressionOptions::zstd(), CompressionOptions::lz4()] {
        let wire = serialize_module_compressed(&module, options).unwrap();
        let decoded = deserialize_module(&wire).unwrap();
        assert_eq!(
            wire[decoded.header.bytecode_offset as usize],
            options.algorithm as u8
        );
        assert_eq!(decoded.bytecode, module.bytecode);
    }
}
