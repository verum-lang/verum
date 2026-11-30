//! QUIC frame parsing preserves the varint success value and maps its error.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn public_frame_decoder_preserves_offsets_payloads_and_varint_errors() {
    let module = source::module_from_units(
        include_str!("fixtures/quic_frame_decoder.symbols"),
        "net/quic/frame.vr",
        r#"
            fn check_stream(buf: &[Byte], offset: UInt64, first: Byte) -> Bool {
                match decode_frame(buf, 0) {
                    Result.Ok((QuicFrame.StreamFrame { stream_id, offset: start, data, fin }, end)) => {
                        stream_id == 7_u64 && start == offset && fin && end == buf.len()
                            && data.len() == 2 && data.as_slice()[0] == first
                            && data.as_slice()[1] == 91_u8
                    },
                    _ => false,
                }
            }
            fn check_frame_reader() -> Int {
                let implicit: [Byte; 4] = [0x09, 7, 32, 91];
                let explicit: [Byte; 6] = [0x0f, 7, 11, 2, 63, 91];
                if !check_stream(&implicit[..], 0_u64, 32_u8) { return 4; }
                if !check_stream(&explicit[..], 11_u64, 63_u8) { return 5; }
                let data: [Byte; 4] = [0, 16, 0x40, 0x49];
                match decode_frame(&data[..], 1) {
                    Result.Ok((QuicFrame.MaxData(limit), end)) => {
                        if limit != 73_u64 || end != 4 { return 1; }
                    },
                    _ => return 2,
                }
                let truncated: [Byte; 3] = [0, 16, 0x40];
                match decode_frame(&truncated[..], 1) {
                    Result.Err(FrameError.VarintFailure) => 73,
                    _ => 3,
                }
            }
        "#,
        &[],
    );
    source::check_both_images(module, "core.net.quic.frame.check_frame_reader", 73);
}
