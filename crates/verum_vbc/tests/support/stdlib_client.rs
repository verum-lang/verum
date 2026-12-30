#[allow(dead_code)]
#[path = "checked_stdlib.rs"]
mod checked_stdlib;
#[allow(dead_code)]
#[path = "selected_stdlib.rs"]
pub(super) mod selected_stdlib;

/// Compile an external client against the selected, unmodified standard-library bodies.
pub fn module(symbols: &str, client: &str) -> verum_vbc::VbcModule {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{ItemFailurePolicy, VbcCodegen};

    let mut units: verum_common::List<_> = symbols
        .lines()
        .enumerate()
        .map(|(index, line)| {
            let (path, names) = line.split_once(' ').unwrap_or((line, ""));
            selected_stdlib::source_unit(path, names, index)
        })
        .collect();
    units.push(
        FastParser::new()
            .parse_module_str(client, FileId::new(100))
            .unwrap(),
    );
    checked_stdlib::check_pure_declarations(&mut units);
    let inputs: verum_common::List<_> = units.iter().collect();
    let mut codegen = VbcCodegen::new();
    codegen.initialize();
    codegen.collect_unit_declarations(&inputs).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&inputs, ItemFailurePolicy::Strict)
        .unwrap();
    let mut image = codegen.finalize_module().unwrap();
    image.resolve_protocol_dispatch();
    image
}
