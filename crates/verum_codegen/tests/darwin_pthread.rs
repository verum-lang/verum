#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

fn run(symbols: &str, client: &str) {
    let source = stdlib_client::module(symbols, client);
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&source).unwrap(),
    )
    .unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn a_named_pthread_owns_its_argument_tls_and_join_result() {
    run(
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread.symbols"),
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread.vr"),
    );
}

#[test]
fn captured_workers_are_refused_before_pthread_creation() {
    run(
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread.symbols"),
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread_refusal.vr"),
    );
}

#[test]
fn an_owned_empty_closure_returns_its_worker_argument() {
    run(
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread.symbols"),
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread_empty_closure.vr"),
    );
}
