//! QUIC frame parsing preserves the varint success value and maps its error.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn max_data_preserves_its_varint_and_maps_incomplete_encodings() {
    let module = source::module_from_units(
        include_str!("fixtures/quic_frame_decoder.symbols"),
        "net/quic/frame.vr",
        r#"
            fn check_frame_reader() -> Int {
                let data: [Byte; 4] = [0, 16, 0x40, 0x49];
                match decode_max_data(&data[..], 2) {
                    Result.Ok((QuicFrame.MaxData(limit), end)) => {
                        if limit != 73_u64 || end != 4 { return 1; }
                    },
                    _ => return 2,
                }
                let truncated: [Byte; 3] = [0, 16, 0x40];
                match decode_max_data(&truncated[..], 2) {
                    Result.Err(FrameError.VarintFailure) => 73,
                    _ => 3,
                }
            }
        "#,
        &[],
    );
    source::check_both_images(module, "core.net.quic.frame.check_frame_reader", 73);
}
