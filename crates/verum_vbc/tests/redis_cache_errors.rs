//! Exercise the Redis adapter's synchronous error conversion through Result.map_err.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn redis_error_payloads_survive_cache_conversion() {
    let module = source::module_from_units(
        include_str!("fixtures/text_mutation.symbols"),
        "cache/adapters/redis.vr",
        r#"
        fn convert_error(error: RedisError) -> CacheError {
            let reply: Result<Int, RedisError> = Result.Err(error);
            match reply.map_err(redis_to_cache) {
                Result.Err(converted) => converted,
                Result.Ok(_) => panic("error reply became a success"),
            }
        }

        fn verify_cache_errors() -> Int {
            let success: Result<Int, RedisError> = Result.Ok(43);
            assert(match success.map_err(redis_to_cache) {
                Result.Ok(value) => value == 43, _ => false,
            });
            assert(match convert_error(RedisError.NotFound("key-1")) {
                CacheError.NotFound(key) => key == "key-1", _ => false,
            });
            assert(match convert_error(RedisError.Network("reset")) {
                CacheError.Network(reason) => reason == "reset", _ => false,
            });
            assert(match convert_error(RedisError.TypeMismatch { expected: "text", found: "set" }) {
                CacheError.TypeMismatch { expected, found } => expected == "text" && found == "set",
                _ => false,
            });
            assert(match convert_error(RedisError.Auth("denied")) {
                CacheError.Backend(reason) => reason == "auth: denied", _ => false,
            });
            assert(match convert_error(RedisError.InvalidReply("invalid tag")) {
                CacheError.Backend(reason) => reason == "invalid reply: invalid tag", _ => false,
            });
            assert(match convert_error(RedisError.RedirectLoop { hops: 17 }) {
                CacheError.Backend(reason) => reason == "cluster redirect loop: 17 hops", _ => false,
            });
            assert(match convert_error(RedisError.Backend("server busy")) {
                CacheError.Backend(reason) => reason == "server busy", _ => false,
            });
            43
        }
        "#,
        &[
            ("redis/mod.vr", "mount:RedisError"),
            ("redis/client.vr", "RedisError"),
            ("cache/types.vr", "CacheError"),
            (
                "cache/adapters/redis.vr",
                "redis_to_cache mount:Result mount:RedisError mount:CacheError",
            ),
            ("base/result.vr", "Result<T,E>.map_err"),
        ],
    );
    source::check_both_images(module, "core.cache.adapters.redis.verify_cache_errors", 43);
}
