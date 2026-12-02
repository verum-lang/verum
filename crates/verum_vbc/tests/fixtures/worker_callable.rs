#[path = "canonical_drop.rs"]
mod canonical_drop;

pub const INVALID_QUERIES: [&str; 5] = [
    r#"@intrinsic("callable_is_environment_free") fn inspect(value: Int) -> Bool;
       fn main() -> Int { if inspect(23) { 1 } else { 0 } }"#,
    r#"@intrinsic("callable_is_environment_free") fn inspect(value: fn() -> Int) -> Bool;
       fn number() -> Int { 23 }
       fn main() -> Int { if inspect(number) { 1 } else { 0 } }"#,
    r#"@intrinsic("callable_is_environment_free") fn inspect(value: &mut fn() -> Int) -> Bool;
       fn number() -> Int { 23 }
       fn main() -> Int { let mut f: fn() -> Int = number; if inspect(&mut f) { 1 } else { 0 } }"#,
    r#"@intrinsic("callable_is_environment_free") fn inspect(value: &async fn() -> Int) -> Bool;
       async fn number() -> Int { 23 }
       fn main() -> Int { let f: async fn() -> Int = number; if inspect(&f) { 1 } else { 0 } }"#,
    r#"@intrinsic("callable_is_environment_free") fn inspect(value: &fn() -> Int) -> Int;
       fn number() -> Int { 23 }
       fn main() -> Int { let f: fn() -> Int = number; inspect(&f) }"#,
];

pub fn module() -> verum_vbc::VbcModule {
    let parsed = verum_fast_parser::Parser::new(include_str!("worker_callable_environment.vr"))
        .parse_module().unwrap();
    let mut generator = verum_vbc::codegen::VbcCodegen::new();
    canonical_drop::initialize(&mut generator);
    generator.compile_additional_module(&parsed).unwrap()
}
