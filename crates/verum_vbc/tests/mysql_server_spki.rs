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

#[test]
fn the_public_mysql_parser_checks_the_pem_label_key_type_and_der_boundary() {
    let module = joined_task::module_with_rosters(
        "database/mysql/auth/caching_sha2.vr",
        &joined_task::probe_source("mysql_server_pubkey.vr"),
        &["pem_reader.symbols", "mysql_server_spki.symbols", "mysql_server_pubkey.symbols"],
    );
    joined_task::check_both_images(module, "core.database.mysql.auth.caching_sha2.probe_server_key", 73);
}
