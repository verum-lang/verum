#[path = "../support/stdlib_client.rs"]
mod stdlib_client;

pub fn module() -> verum_vbc::VbcModule {
    stdlib_client::module(include_str!("heap_callable_slot.symbols"), include_str!("heap_callable_slot.vr"))
}
