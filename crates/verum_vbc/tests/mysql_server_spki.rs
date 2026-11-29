#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn a_complete_rsa_spki_transfers_its_modulus_and_exponent() {
    let module = joined_task::module_with_rosters(
        "security/x509/spki.vr",
        &joined_task::probe_source("mysql_server_spki.vr"),
        &["mysql_server_spki.symbols"],
    );
    joined_task::check_both_images(module, "core.security.x509.spki.probe_server_spki", 73);
}
