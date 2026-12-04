#[allow(dead_code)]
#[path = "../support/selected_stdlib.rs"]
mod selected_stdlib;

pub const NUMERICAL: &str = include_str!("../../../../vcs/specs/core/math/autodiff_scalar_jvp.vr");
pub const NESTED: &str = include_str!("../../../../vcs/specs/core/math/autodiff_nested_jvp.vr");
pub const COMPOSITE: &str = include_str!("../../../../vcs/specs/core/math/autodiff_jvp_carrier.vr");

pub fn program(clients: &[(&str, &str)]) -> verum_vbc::VbcModule {
    use verum_ast::FileId;
    use verum_common::{List, Text};
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};

    let mut units = List::new();
    for (index, line) in include_str!("autodiff_scalar_jvp.symbols")
        .lines()
        .enumerate()
    {
        let (file, symbols) = line.split_once(' ').unwrap();
        let owner: Text = format!("core.{}", file.trim_end_matches(".vr").replace('/', ".")).into();
        units.push((owner, selected_stdlib::source_unit(file, symbols, index)));
    }
    for (i, (name, source)) in clients.iter().enumerate() {
        let unit = FastParser::new()
            .parse_module_str(source, FileId::new(100 + i as u32))
            .unwrap();
        units.push(((*name).into(), unit));
    }
    let input: List<_> = units
        .iter()
        .map(|(owner, ast)| (owner.as_str(), ast))
        .collect();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new(""));
    compiler.initialize();
    compiler.collect_owned_unit_declarations(&input).unwrap();
    compiler.resolve_pending_imports();
    compiler
        .compile_owned_unit_items(&input, ItemFailurePolicy::Strict)
        .unwrap();
    let mut module = compiler.finalize_module().unwrap();
    module.resolve_protocol_dispatch();
    module
}
