use super::*;

#[test]
fn request_requires_named_string_fields_exactly_once() {
    let input = br#" {"declaration":"f","source":"s","profile":"p"} "#;
    let request = parse_request(input).unwrap();
    assert_eq!(request.source, "s");
    assert_eq!(request.profile, "p");
    assert_eq!(request.declaration, "f");
    for invalid in [
        r#"["p","s","f"]"#,
        r#"{"profile":"p","source":"s","declaration":"f","s\u006furce":"s"}"#,
        r#"{"profile":"p","source":true,"declaration":"f"}"#,
        r#"{"profile":"p","source":"s","declaration":"f","status":"verified"}"#,
        r#"{"profile":"p","source":"s","declaration":"f"} {}"#,
    ] {
        assert_eq!(
            parse_request(invalid.as_bytes()).unwrap_err(),
            "invalid_request"
        );
    }
}

#[test]
fn judgment_framing_preserves_the_submitted_line_and_requires_an_object() {
    let header = b"{}\n";
    // The kernel decoder owns the fields. This layer only verifies framing.
    let packet = b"{}\n  {\"profile\":\"p\"} \n";
    assert_eq!(judgment_line(packet, header), Ok(&packet[header.len()..]));
    for body in ["[\"p\",{},{}]\n", "{}\n{}\n", " \n"] {
        let packet = [header.as_slice(), body.as_bytes()].concat();
        assert_eq!(judgment_line(&packet, header), Err("expected_one_judgment"));
    }
    assert_eq!(judgment_line(b"{}\n{}", header), Err("truncated"));
    assert_eq!(judgment_line(b"[]\n{}\n", header), Err("binding_mismatch"));
}

#[test]
fn assignment_is_receiver_owned_and_requires_a_flat_bool_array() {
    let replay_args = ["worker", "pin", "proof"];
    for mode in ["replay-false", "replay-false-exact"] {
        assert_eq!(assignment(mode, &replay_args), Err("missing_assignment"));
    }
    assert_eq!(assignment("prepare-false", &[]), Err("missing_assignment"));
    assert_eq!(assignment("replay", &replay_args).unwrap(), None);
    let row = assignment("emit-false", &["[true,false]"])
        .unwrap()
        .unwrap();
    assert_eq!(row.as_slice(), &[true, false]);
    assert!(
        assignment("prepare-false", &["[]"])
            .unwrap()
            .unwrap()
            .is_empty()
    );
    for invalid in [
        "null",
        "[null]",
        "[1]",
        r#"["true"]"#,
        "[[true]]",
        "false",
        "[true] []",
        "{}",
    ] {
        assert_eq!(
            assignment("emit-false", &[invalid]),
            Err("invalid_assignment")
        );
    }
}
