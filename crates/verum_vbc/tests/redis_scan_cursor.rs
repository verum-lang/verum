//! Redis accepts integer, simple string and bulk string cursors in SCAN replies.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn scan_cursor_decodes_both_wire_strings_and_keeps_errors() {
    let module = source::module_from_units(
        concat!(
            include_str!("fixtures/text_mutation.symbols"),
            include_str!("fixtures/redis_scan_cursor.symbols")
        ),
        "redis/commands.vr",
        r#"
        fn cursor_value(reply: RespValue) -> Int {
            match expect_text_int(&reply) {
                Result.Ok(value) => value,
                _ => panic("expected a valid cursor"),
            }
        }

        fn cursor_error(reply: RespValue, expected: Text) -> Bool {
            match expect_text_int(&reply) {
                Result.Err(RedisError.InvalidReply(reason)) => reason == expected,
                _ => panic("expected a rejected cursor"),
            }
        }

        fn verify_scan_cursor() -> Int {
            assert(cursor_value(RespValue.Integer(47)) == 47);
            assert(cursor_value(RespValue.SimpleString("-31")) == -31);
            assert(cursor_value(RespValue.BulkString([49_u8, 55_u8])) == 17);
            assert(cursor_error(RespValue.SimpleString("x-1"), "int parse: x-1"));
            assert(cursor_error(RespValue.BulkString([120_u8]), "int parse: x"));
            assert(cursor_error(RespValue.SimpleString("9223372036854775808"),
                "int parse: 9223372036854775808"));
            assert(cursor_error(RespValue.NullBulk, "expected integer or text-int"));
            47
        }
        "#,
        &[],
    );
    source::check_both_images(module, "core.redis.commands.verify_scan_cursor", 47);
}
