//! Actual GET and ZSCORE decoding across RESP2, RESP3 and error replies.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn redis_optional_payloads_preserve_absent_values_and_errors() {
    let module = source::module_from_units(
        concat!(
            include_str!("fixtures/text_mutation.symbols"),
            include_str!("fixtures/redis_scan_cursor.symbols"),
            include_str!("fixtures/text_decimal_float.symbols"),
        ),
        "redis/commands.vr",
        r#"
        fn verify_mapped_replies() -> Int {
            let text = optional_bulk_text(Maybe.Some([195_u8, 169_u8]));
            assert(match &text { Result.Ok(Maybe.Some(s)) => *s == "é", _ => false });
            assert(match optional_bulk_text(Maybe.None) { Result.Ok(Maybe.None) => true, _ => false });
            assert(match optional_bulk_text(Maybe.Some([255_u8])) {
                Result.Err(RedisError.InvalidReply(_)) => true, _ => false,
            });
            assert(match decode_score(RespValue.BulkString([51_u8, 46_u8, 53_u8])) {
                Result.Ok(Maybe.Some(score)) => score == 3.5, _ => false,
            });
            assert(match decode_score(RespValue.Double(-1.25)) {
                Result.Ok(Maybe.Some(score)) => score == -1.25, _ => false,
            });
            assert(match decode_score(RespValue.NullBulk) { Result.Ok(Maybe.None) => true, _ => false });
            assert(match decode_score(RespValue.Nil_) { Result.Ok(Maybe.None) => true, _ => false });
            assert(match decode_score(RespValue.BulkString([120_u8])) {
                Result.Err(RedisError.InvalidReply(_)) => true, _ => false,
            });
            assert(match decode_score(RespValue.Error_("denied")) {
                Result.Err(RedisError.Backend(reason)) => reason == "denied", _ => false,
            });
            37
        }
        "#,
        &[
            ("redis/commands.vr", "optional_bulk_text decode_score mount:Some mount:Maybe mount:List"),
            ("base/result.vr", "Result<T,E>.map"),
            ("base/mod.vr", "Some"),
        ],
    );
    source::check_both_images(module, "core.redis.commands.verify_mapped_replies", 37);
}
