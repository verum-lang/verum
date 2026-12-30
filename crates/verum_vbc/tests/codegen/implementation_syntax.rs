//! A proof header must reference precisely the immutable tree of its carrier.
use super::{ImplementationHeader, VbcCodegen};
use crate::codegen::CodegenConfig;
use verum_ast::ItemKind;
use verum_fast_parser::Parser;

#[test]
fn proof_header_reuses_the_carriers_checked_syntax() {
    let module = Parser::new("implement Visitor for Packet {}")
        .parse_module()
        .unwrap();
    let ItemKind::Impl(implementation) = &module.items[0].kind else {
        panic!("expected an implementation");
    };
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("api"));
    cg.record_implementation_header(implementation, "api")
        .unwrap();
    cg.record_implementation_header(implementation, "api")
        .unwrap();
    assert_eq!(cg.implementation_headers.len(), 1);
    let header = &cg.implementation_headers[0];
    let syntax = header.source.declaration_ref().unwrap();
    assert!(std::ptr::eq(header.declaration.as_ref(), syntax));
    let imported =
        ImplementationHeader::checked(header.source.clone(), implementation.span).unwrap();
    assert!(std::ptr::eq(imported.declaration.as_ref(), syntax));

    // An identical shape in another lexical scope is a separate authority.
    cg.record_implementation_header(implementation, "foreign")
        .unwrap();
    assert_eq!(cg.implementation_headers.len(), 2);
    assert_eq!(cg.implementation_headers[0].source.origin_module(), "api");
    assert_eq!(
        cg.implementation_headers[1].source.origin_module(),
        "foreign"
    );
    assert_ne!(
        cg.implementation_headers[0].source,
        cg.implementation_headers[1].source
    );
}
