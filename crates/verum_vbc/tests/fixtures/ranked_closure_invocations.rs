use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, CodegenResult, ItemFailurePolicy, VbcCodegen},
};

pub const SOURCE: &str = include_str!("ranked_closure_invocations.vr");

pub fn compile(source: &str) -> VbcModule {
    checked_compile(source).unwrap()
}

pub fn checked_compile(source: &str) -> CodegenResult<VbcModule> {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("ranked"));
    codegen.collect_unit_declarations(&[&ast])?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)?;
    codegen.finalize_module_from_state()
}
