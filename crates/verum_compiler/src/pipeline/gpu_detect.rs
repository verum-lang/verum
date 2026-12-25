//! Scan the entry AST before checking. Imported kernels are visible in the
//! specialized bytecode, where the same device selector marks each declaration.

use super::CompilationPipeline;
use verum_ast::{
    Attribute, Module,
    decl::{ImplItemKind, ItemKind},
};

impl<'s> CompilationPipeline<'s> {
    pub(super) fn detect_gpu_kernels(module: &Module) -> bool {
        module.items.iter().any(|item| match &item.kind {
            ItemKind::Function(func) => {
                item.attributes.iter().any(Attribute::targets_gpu)
                    || func.attributes.iter().any(Attribute::targets_gpu)
            }
            ItemKind::Impl(implementation) => implementation.items.iter().any(|member| {
                matches!(&member.kind, ImplItemKind::Function(func)
                    if member.attributes.iter().any(Attribute::targets_gpu)
                        || func.attributes.iter().any(Attribute::targets_gpu))
            }),
            _ => false,
        })
    }
}
