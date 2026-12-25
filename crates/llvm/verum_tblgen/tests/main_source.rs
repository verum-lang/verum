use verum_tblgen::{TableGenParser, error::TableGenError};

#[test]
fn missing_main_source_is_a_diagnostic_and_the_next_parse_works() {
    for parser in [
        TableGenParser::new(),
        TableGenParser::new().add_include_directory("."),
    ] {
        let error = parser.parse().unwrap_err();
        assert_eq!(error.error(), &TableGenError::MainSourceCount(0));
    }

    let records = TableGenParser::new()
        .add_source("class Parent; def Child : Parent;")
        .unwrap()
        .parse()
        .unwrap();
    assert!(records.def("Child").unwrap().subclass_of("Parent"));
}

#[test]
fn additional_main_sources_are_never_silently_ignored() {
    let error = TableGenParser::new()
        .add_source_raw(c"def First;")
        .unwrap()
        .add_source("def Second;")
        .unwrap()
        .add_source_file("would-be-ignored.td")
        .parse()
        .unwrap_err();
    assert_eq!(error.error(), &TableGenError::MainSourceCount(3));

    let records = TableGenParser::new()
        .add_source_raw(c"def Only;")
        .unwrap()
        .parse()
        .unwrap();
    assert!(records.def("Only").is_ok());
}
