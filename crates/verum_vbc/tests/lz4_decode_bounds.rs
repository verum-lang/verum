//! The VBC section size, LZ4 length prefix and decoded byte count must agree.

#![cfg(feature = "compression")]

use verum_vbc::VbcError;
use verum_vbc::compression::decompress;
use verum_vbc::format::CompressionAlgorithm;

fn assert_decode_error(input: &[u8], expected: u32, message: &str) {
    match decompress(input, CompressionAlgorithm::Lz4, expected) {
        Err(VbcError::Decompression(reason)) => {
            assert!(
                reason.starts_with(message),
                "unexpected diagnostic {reason}"
            );
        }
        Err(error) => panic!("wrong error category {error:?}"),
        Ok(output) => panic!("accepted {} bytes", output.len()),
    }
}

#[test]
fn truncated_prefix_is_a_codec_error() {
    for length in 0..4 {
        assert_decode_error(&[0; 4][..length], 0, "lz4 decompress:");
    }
}

#[test]
fn mismatching_prefix_takes_precedence_over_missing_body() {
    // Neither side may force a large allocation before the cross-check.
    for (expected, declared) in [(1, u32::MAX), (u32::MAX, 1)] {
        assert_decode_error(
            &declared.to_le_bytes(),
            expected,
            &format!("lz4 size mismatch: expected {expected}, got {declared} (block prefix)"),
        );
    }
}

#[test]
fn shorter_output_cannot_return_padding() {
    // 0x20 introduces two literal bytes, with room for three.
    assert_decode_error(
        &[3, 0, 0, 0, 0x20, b'a', b'b'],
        3,
        "lz4 size mismatch: expected 3, got 2",
    );
}

#[test]
fn longer_output_exceeds_the_section_bound() {
    assert_decode_error(&[1, 0, 0, 0, 0x20, b'a', b'b'], 1, "lz4 decompress:");
}

#[test]
fn damaged_body_preserves_the_codec_diagnostic() {
    let input = [2, 0, 0, 0, 0x20, b'a'];
    let reason = lz4_flex::block::decompress_into(&input[4..], &mut [0; 2]).unwrap_err();
    assert_decode_error(&input, 2, &format!("lz4 decompress: {reason}"));
}

#[test]
fn size_prefixed_blocks_roundtrip_at_literal_and_match_boundaries() {
    let bytes: [u8; 65537] = std::array::from_fn(|i| (i % 251) as u8);
    for length in [0, 1, 14, 15, 16, 251, 255, 256, 257, 65535, 65536, 65537] {
        let expected = &bytes[..length];
        let data = lz4_flex::compress_prepend_size(expected);
        assert_eq!(
            decompress(&data, CompressionAlgorithm::Lz4, length as u32).unwrap(),
            expected,
        );
    }
}
