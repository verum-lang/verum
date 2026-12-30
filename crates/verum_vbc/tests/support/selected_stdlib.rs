use verum_ast::{
    FileId, ItemKind, Module,
    decl::{
        ImplItemKind, ImplKind, MountTree, MountTreeKind, ProtocolItem, ProtocolItemKind,
        TypeDeclBody,
    },
    pretty::format_type,
};
use verum_fast_parser::FastParser;

/// Isolate a source carrier's data declaration when a fixture supplies its own
/// protocols and conversion implementations.
#[allow(
    dead_code,
    reason = "Only fixtures replacing implementations use this projection"
)]
pub fn nominal_declaration(path: &str, name: &str, index: usize) -> Module {
    let mut unit = source_unit(path, name, index);
    unit.items
        .retain(|item| matches!(item.kind, ItemKind::Module(_) | ItemKind::Type(_)));
    unit
}

pub fn source_unit(path: &str, symbols: &str, index: usize) -> Module {
    let source = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../core")
            .join(path),
    )
    .unwrap();
    let mut unit = FastParser::new()
        .parse_module_str(&source, FileId::new(index as u32 + 1))
        .unwrap();
    if symbols == "*" {
        return unit;
    }
    let selected = |name: &str| symbols.split_whitespace().any(|symbol| symbol == name);
    // Partial source images can select the imports their declarations use.
    // Keep the original paths, aliases and visibility of every selected leaf.
    let mounts: verum_common::Set<_> = symbols
        .split_whitespace()
        .filter_map(|symbol| symbol.strip_prefix("mount:"))
        .collect();
    let keep_requirement = |owner: &str, item: &ProtocolItem| {
        let prefix = format!("{owner}#");
        if !symbols
            .split_whitespace()
            .any(|symbol| symbol.starts_with(&prefix))
        {
            return true;
        }
        match &item.kind {
            ProtocolItemKind::Function { decl, .. } => selected(&format!("{prefix}{}", decl.name)),
            _ => true,
        }
    };
    unit.items.retain_mut(|item| match &mut item.kind {
        ItemKind::Module(decl) if path == "mod.vr" && decl.name.as_str() == "prelude" && decl.items.is_some() => {
            decl.items.as_mut().unwrap().retain(|entry| matches!(entry.kind, ItemKind::Mount(_)));
            true
        }
        ItemKind::Module(decl) => decl.items.is_none(),
        ItemKind::Context(decl) => selected(decl.name.as_str()),
        ItemKind::Mount(decl) if !mounts.is_empty() => retain_selected_mounts(&mut decl.tree, &mounts),
        ItemKind::Mount(decl) if matches!(path, "base/mod.vr" | "intrinsics/mod.vr") => {
            match &decl.tree.kind {
                MountTreeKind::Glob(prefix) => selected(&format!("{}.*", prefix.last_segment_name())),
                MountTreeKind::Nested { trees, .. } => trees.iter().any(|tree|
                    matches!(&tree.kind, MountTreeKind::Path(path) if selected(path.last_segment_name()))
                ),
                _ => false,
            }
        }
        ItemKind::Mount(_) => true,
        ItemKind::Const(decl) => selected(decl.name.as_str()) || selected("*const"),
        ItemKind::Static(decl) => selected(decl.name.as_str()),
        ItemKind::ExternBlock(block) => {
            block.functions.retain(|function| selected(function.name.as_str()));
            !block.functions.is_empty()
        }
        ItemKind::Type(decl) => {
            if let TypeDeclBody::Protocol(body) = &mut decl.body {
                body.items.retain(|item| keep_requirement(decl.name.as_str(), item));
            }
            selected(decl.name.as_str())
        }
        ItemKind::Protocol(decl) => {
            decl.items.retain(|item| keep_requirement(decl.name.as_str(), item));
            selected(decl.name.as_str())
        }
        ItemKind::Function(decl) => selected(decl.name.as_str()),
        ItemKind::Impl(decl) => {
            let owner = match &decl.kind {
                ImplKind::Inherent(ty) => format_type(ty).replace(" ", "").to_string(),
                ImplKind::Protocol { protocol, for_type, .. } => format!("{protocol}@{}", format_type(for_type).replace(" ", "")),
            };
            if decl.items.is_empty() { return selected(&owner); }
            let keep_method = |f: &verum_ast::FunctionDecl| selected(&format!("{owner}.{}", f.name));
            let keep_impl = decl.items.iter().any(|item| match &item.kind {
                ImplItemKind::Function(f) => keep_method(f),
                ImplItemKind::Type { name, .. } | ImplItemKind::Const { name, .. } =>
                    selected(&format!("{owner}.{name}")),
                _ => false,
            });
            if keep_impl {
                decl.items.retain(|item| match &item.kind {
                    ImplItemKind::Function(f) => keep_method(f),
                    _ => true,
                });
            }
            keep_impl
        }
        _ => false,
    });
    unit
}

fn retain_selected_mounts(tree: &mut MountTree, names: &verum_common::Set<&str>) -> bool {
    match &mut tree.kind {
        MountTreeKind::Path(path) => {
            let binding = tree
                .alias
                .as_ref()
                .map_or_else(|| path.last_segment_name(), |alias| alias.as_str());
            names.contains(&binding)
        }
        MountTreeKind::Nested { trees, .. } => {
            trees.retain_mut(|child| retain_selected_mounts(child, names));
            !trees.is_empty()
        }
        MountTreeKind::Glob(_) | MountTreeKind::File { .. } => false,
    }
}
