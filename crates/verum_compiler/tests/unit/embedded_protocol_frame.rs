use super::*;
use crate::pipeline::protocol_seed::embedded_protocols;
use verum_common::List;

#[path = "../support/test_process.rs"]
mod test_process;

#[test]
fn protocol_bootstrap_leaves_general_source_reader_cold() {
    const CHILD: &str = "VERUM_TEST_PROTOCOL_FRAME";
    const MARKER: &str = "verified-protocol-frame";
    if std::env::var_os(CHILD).is_none() {
        let result = test_process::command!(protocol_bootstrap_leaves_general_source_reader_cold)
            .env(CHILD, "1")
            .output()
            .unwrap();
        let stderr = Text::from_utf8_lossy(&result.stderr);
        assert!(
            result.status.success() && stderr.contains(MARKER),
            "{stderr}"
        );
        return;
    }

    assert!(!source_reader_initialized());
    let user = verum_fast_parser::Parser::new("fn main() -> Int { 42 }")
        .parse_module()
        .unwrap();
    let executable = crate::single_module::compile_module_with_stdlib(
        &user,
        verum_vbc::codegen::CodegenConfig::new("client"),
        false,
    )
    .expect("standalone VBC compilation");
    assert!(!executable.functions.is_empty());
    assert!(!source_reader_initialized());

    let module = embedded_protocols()
        .unwrap()
        .expect("real protocol companion");
    let second = embedded_protocols().unwrap().unwrap();
    assert!(std::ptr::eq(module, second));
    let source = protocol_source().unwrap().unwrap();
    assert!(std::ptr::eq(source, protocol_source().unwrap().unwrap()));
    assert!(!source_reader_initialized());

    // The SDK receives exactly these compressed bytes and this path reader.
    let bytes = source_archive_bytes();
    let frame = PROTOCOL_FRAME.as_ref().unwrap();
    assert!(frame.start > 0 && frame.end < bytes.len());
    assert_eq!(frame.size, source.len());
    let archive = get_embedded_stdlib().expect("complete SDK archive");
    assert!(source_reader_initialized());
    assert_eq!(archive.get_file("base/protocols.vr"), Some(source));
    assert_eq!(archive.data, zstd::decode_all(bytes).unwrap());
    eprintln!("{MARKER}");
}

#[test]
fn a_corrupted_protocol_frame_is_not_an_absent_or_alternate_source() {
    let frame = PROTOCOL_FRAME.as_ref().unwrap();
    let bytes = source_archive_bytes();
    assert!(frame.decode(&bytes[..frame.end - 1]).is_err());

    let mut changed: List<u8> = bytes.to_vec().into();
    changed[frame.start] ^= 1;
    assert_eq!(
        frame.decode(changed.as_slice()).unwrap_err(),
        "compressed frame digest mismatch"
    );
    assert!(StdlibArchive::from_compressed(changed.as_slice()).is_none());

    let mut wrong = ProtocolFrame { ..*frame };
    wrong.source_hash[0] ^= 1;
    assert_eq!(
        wrong.decode(bytes).unwrap_err(),
        "source length or digest mismatch"
    );
    // Damage outside the selected range cannot require an early read of
    // unrelated source frames. A full SDK read still rejects this stream.
    changed[frame.start] ^= 1;
    changed[0] ^= 1;
    assert_eq!(
        frame.decode(changed.as_slice()).unwrap(),
        frame.decode(bytes).unwrap()
    );
    assert!(StdlibArchive::from_compressed(changed.as_slice()).is_none());
}
