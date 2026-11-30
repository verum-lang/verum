//! A selected sum case can supply the synchronous callback of the real Result.map.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

const CASES: &str = "mod.vr\nbase/mod.vr Maybe Some Result\nbase/maybe.vr Maybe\nbase/result.vr Result Result<T,E>.map\nbase/protocols.vr Drop Drop#drop\nredis/commands.vr mount:Result mount:Maybe mount:Some";

#[test]
fn mapped_cases_keep_the_selected_owner_and_payload() {
    let module = source::module_from_units(
        CASES,
        "redis/commands.vr",
        r#"
        type Packet<T> is Empty | Wrap(T);
        type Other is Wrap(Int) | Empty;

        fn mapped_cases() -> Int {
            let success: Result<Text, Int> = Result.Ok("channel");
            assert(match success.map(Some) {
                Result.Ok(Maybe.Some(value)) => value == "channel", _ => false,
            });
            let failure: Result<Text, Int> = Result.Err(19);
            assert(match failure.map(Some) { Result.Err(code) => code == 19, _ => false });
            let first: Result<Int, Text> = Result.Ok(21);
            let second: Result<Int, Text> = Result.Ok(16);
            let a = match first.map(Packet.Wrap) { Result.Ok(Packet.Wrap(v)) => v, _ => 0 };
            let b = match second.map(Other.Wrap) { Result.Ok(Other.Wrap(v)) => v, _ => 0 };
            let bind: fn(Int) -> Packet<Int> = Packet.Wrap;
            assert(match bind(53) { Packet.Wrap(value) => value == 53, _ => false });
            let qualified: Result<Int, Text> = Result.Ok(67);
            assert(match qualified.map(core.redis.commands.Other.Wrap) {
                Result.Ok(Other.Wrap(value)) => value == 67, _ => false,
            });
            a + b
        }
        "#,
        &[],
    );
    source::check_both_images(module, "core.redis.commands.mapped_cases", 37);
}

#[test]
fn passing_a_droppable_payload_to_a_case_transfers_it_once() {
    let module = source::module_from_units(
        CASES,
        "redis/commands.vr",
        r#"
        mount core.base.protocols.Drop;
        type Counter is { drops: Int };
        type affine Ticket is { counter: &mut Counter, number: Int };
        implement Drop for Ticket {
            fn drop(&mut self) { self.counter.drops = self.counter.drops + 1; }
        }
        type Envelope<T> is Item(T) | Empty;
        fn check_drops() -> Int {
            let mut counter = Counter { drops: 0 };
            {
                let input: Result<Ticket, Int> = Result.Ok(Ticket { counter: &mut counter, number: 37 });
                let wrapped: Result<Envelope<Ticket>, Int> = input.map(Envelope.Item);
                assert(match &wrapped {
                    Result.Ok(Envelope.Item(ticket)) => ticket.number == 37, _ => false,
                });
                assert(counter.drops == 0);
            }
            counter.drops
        }
    "#,
        &[],
    );
    source::check_both_images(module, "core.redis.commands.check_drops", 1);
}

#[test]
fn an_unresolved_case_result_cannot_supply_an_owned_callable_signature() {
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    let program = verum_fast_parser::Parser::new(
        r#"
        type Reply<T, E> is Done(T) | Failed(E);
        fn ambiguous() -> Int { let f = Reply.Done; 0 }
    "#,
    )
    .parse_module()
    .unwrap();
    let error = VbcCodegen::with_config(CodegenConfig::new("missing_case_type"))
        .compile_module(&program)
        .expect_err("E has no selected binding");
    assert!(
        error
            .to_string()
            .contains("payload constructor requires a complete declaration"),
        "{error}"
    );
}
