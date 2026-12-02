#[path = "canonical_drop.rs"]
mod canonical_drop;

pub fn module() -> verum_vbc::VbcModule {
    let source = include_str!("borrowed_temporary_callable.vr");
    let parsed = verum_fast_parser::Parser::new(source).parse_module().unwrap();
    let mut compiler = verum_vbc::codegen::VbcCodegen::new();
    canonical_drop::initialize(&mut compiler);
    compiler.compile_additional_module(&parsed).unwrap()
}
