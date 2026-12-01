use super::*;
use std::path::Path;
use verum_fast_parser::FastParser;

#[derive(Clone, Copy)]
enum Outcome {
    Accepted,
    Dangling,
    UnknownDestination,
    // These retains carry the stored external reference past the guard. Accept
    // a proven result, while recognizing the specific conservative diagnostic.
    ExternalPayload,
}

#[test]
fn guarded_handles_retain_their_payload_but_borrowed_slots_expire() {
    use Outcome::{Accepted, Dangling, ExternalPayload, UnknownDestination};

    let cases = [
        ("guard_probe_plain", Accepted),
        ("guard_probe_variant", Accepted),
        ("guard_probe_guarded", Accepted),
        ("guard_probe_guarded_variant", Accepted),
        ("guard_probe_static", Accepted),
        ("guard_probe_ref_variant", Accepted),
        ("guard_redirect_owned", Accepted),
        ("guard_probe_bad_borrowed", Dangling),
        ("guard_probe_bad_local_read", Dangling),
        ("guard_probe_guard_ref", Dangling),
        ("guard_probe_local_slot_ref", Dangling),
        ("guard_probe_stored", Dangling),
        ("guard_redirect_call", Dangling),
        ("guard_redirect_reborrow", Dangling),
        ("guard_probe_bad_parameter", UnknownDestination),
        ("guard_probe_bad_static_plain", UnknownDestination),
        ("guard_probe_stored_global", UnknownDestination),
        ("guard_redirect_borrow_in", UnknownDestination),
        ("guard_redirect_guard_input", UnknownDestination),
        ("guard_probe_ref_guard", ExternalPayload),
        ("guard_probe_ref_static", ExternalPayload),
    ];
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/guard_payloads");
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let parser = FastParser::new();
    for (name, expected) in cases {
        let path = fixtures.join(format!("{name}.vr"));
        let source = std::fs::read_to_string(&path).unwrap();
        let file = session.load_source_string(&source, path).unwrap();
        let module = parser.parse_module_str(&source, file).unwrap();
        let owner = format!("core.{name}");
        register_sources(&registry, [(owner.as_str(), name, &module)]).unwrap();
        let result =
            check_source_module(&mut phase.configured_checker(), &owner, &module, &registry);
        let agrees = match (&result, expected) {
            (Ok(()), Accepted | ExternalPayload) => true,
            (Err(errors), Dangling) => errors.iter().any(|e| e.code() == Some("E312")),
            (Err(errors), UnknownDestination) => errors.iter().any(|e| {
                e.message()
                    .contains("cannot establish the original carrier")
                    || e.code() == Some("E312")
            }),
            (Err(errors), ExternalPayload) => {
                errors.len() == 1
                    && errors[0].code() == Some("E312")
                    && errors[0]
                        .message()
                        .contains("`held` does not live long enough")
            }
            _ => false,
        };
        assert!(agrees, "{name}: {result:#?}");
    }
}
