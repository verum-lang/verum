#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn nested_success_transfers_the_ticket_while_failure_and_borrow_preserve_the_owner() {
    let module = source::module_from_units(
        "base/protocols.vr Drop\nbase/maybe.vr Maybe\nbase/result.vr Result\nmod.vr",
        "mod.vr",
        r#"
mount core.base.protocols.Drop;
type Ledger is { retired: Int };
type affine Ticket is { ledger: &mut Ledger, digit: Int };
implement Drop for Ticket {
    fn drop(&mut self) { self.ledger.retired = self.ledger.retired * 10 + self.digit; }
}
type Packet is Parked(Ticket, Int) | Vacant;
fn issue(ledger: &mut Ledger, fail: Bool) -> Result<Result<Packet, Int>, Int> {
    if fail { return Result.Ok(Result.Err(19)); }
    let item = Ticket { ledger, digit: 7 };
    Result.Ok(Result.Ok(Packet.Parked(item, 3)))
}
fn inspect(packet: &Packet) -> Maybe<&Packet> { Maybe.Some(packet) }
fn read(packet: &Packet) -> Maybe<Int> {
    match inspect(packet)? {
        Packet.Parked(item, id) => Maybe.Some(item.digit + id),
        Packet.Vacant => Maybe.None,
    }
}
fn acquire(ledger: &mut Ledger, fail: Bool) -> Result<Int, Int> {
    let (item, id) = match (issue(ledger, fail)?)? {
        Packet.Parked(ticket, number) => (ticket, number),
        Packet.Vacant => return Result.Err(23),
    };
    if ledger.retired != 0 { return Result.Err(29); }
    Result.Ok(item.digit + id)
}
fn probe() -> Int {
    let mut ledger = Ledger { retired: 0 };
    match acquire(&mut ledger, true) { Result.Err(19) => {}, _ => return -1 }
    if ledger.retired != 0 { return -2; }
    match acquire(&mut ledger, false) { Result.Ok(10) => {}, _ => return -3 }
    if ledger.retired != 7 { return -4; }
    {
        let packet = Packet.Parked(Ticket { ledger: &mut ledger, digit: 3 }, 5);
        match read(&packet) { Maybe.Some(8) => {}, _ => return -5 }
        if ledger.retired != 7 { return -6; }
    }
    ledger.retired
}
"#,
        &[],
    );
    source::check_both_images(module, "core.probe", 73);
}
