//! The compiler extends shared source derives with the generators exposed to tools.

pub mod builder;
pub mod cli_command;
pub mod debug;
pub mod default;
pub mod deserialize;
pub mod display;
pub mod error;
pub mod serialize;
pub mod shell_render;

pub(crate) use common::expand_source_derives;
pub use common::{
    DeriveClone, DeriveContext, DeriveEq, DeriveError, DeriveField, DeriveHash, DeriveMacro,
    DeriveMysqlTypedRow, DerivePartialEq, DeriveResult, DeriveTypedRow, FieldInfo, TypeInfo,
    VariantInfo, binary_op, block_expr, bool_lit, clone, field_access, hash, ident_expr, int_lit,
    method_call, mysql_typed_row, partial_eq, path_from_str, self_ref, string_lit, typed_row,
};
use verum_vbc::source::derives as common;
#[cfg(test)]
#[path = "../../tests/unit/clone_registry.rs"]
pub(crate) mod clone_registry_tests;
pub use builder::DeriveBuilder;
pub use cli_command::DeriveCommand;
pub use debug::DeriveDebug;
pub use default::DeriveDefault;
pub use deserialize::DeriveDeserialize;
pub use display::DeriveDisplay;
pub use error::DeriveError as DeriveErrorMacro;
pub use serialize::DeriveSerialize;

/// All compiler derives, including explicit tool requests.
pub struct DeriveRegistry(common::DeriveRegistry);

impl std::ops::Deref for DeriveRegistry {
    type Target = common::DeriveRegistry;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for DeriveRegistry {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl DeriveRegistry {
    /// Create a new registry with all core derives registered
    pub fn new() -> Self {
        let mut registry = common::DeriveRegistry::new();

        // Structural and formatting derives
        registry.register("Debug", Box::new(DeriveDebug));
        registry.register("Default", Box::new(DeriveDefault));
        registry.register("Serialize", Box::new(DeriveSerialize));
        registry.register("Deserialize", Box::new(DeriveDeserialize));
        registry.register("Display", Box::new(DeriveDisplay));
        registry.register("Error", Box::new(DeriveErrorMacro));
        // Builder pattern derive for fluent construction APIs
        registry.register("Builder", Box::new(DeriveBuilder));
        // ShellRender — auto-generate `render()` for typed command DSLs
        registry.register(
            "ShellRender",
            Box::new(self::shell_render::DeriveShellRender),
        );
        // Command — vcli @command derive: lower a `@command`-decorated
        // record type to a CommandSpec factory function. Triggered by
        // the `@command(...)` attribute itself (see `extract_derive_names`)
        // or via explicit `@derive(Command)`. Spec:
        // cli-framework spec §4.
        registry.register("Command", Box::new(DeriveCommand));

        Self(registry)
    }
}

impl Default for DeriveRegistry {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use verum_ast::{ExprKind, Span};

    #[test]
    fn test_registry_creation() {
        let registry = DeriveRegistry::new();

        // All 9 core derives should be registered (8 essential + Builder)
        assert!(registry.get("Debug").is_some());
        assert!(registry.get("Clone").is_some());
        assert!(registry.get("PartialEq").is_some());
        assert!(registry.get("Default").is_some());
        assert!(registry.get("Serialize").is_some());
        assert!(registry.get("Deserialize").is_some());
        assert!(registry.get("Display").is_some());
        assert!(registry.get("Error").is_some());
        // Builder derive for fluent construction
        assert!(registry.get("Builder").is_some());
        // TypedRow derive for postgres typed-row protocol
        assert!(registry.get("TypedRow").is_some());
        // Hash derive — completes the Eq+Hash pair
        assert!(registry.get("Hash").is_some());
        // MysqlTypedRow derive — symmetric to TypedRow
        assert!(registry.get("MysqlTypedRow").is_some());

        // Unknown derives should return None
        assert!(registry.get("Unknown").is_none());
    }

    #[test]
    fn test_helper_functions() {
        let span = Span::default();

        // Test self_ref
        let self_expr = self_ref(span);
        assert!(matches!(self_expr.kind, ExprKind::Path(_)));

        // Test string_lit
        let str_expr = string_lit("test", span);
        assert!(matches!(str_expr.kind, ExprKind::Literal(_)));

        // Test int_lit
        let int_expr = int_lit(42, span);
        assert!(matches!(int_expr.kind, ExprKind::Literal(_)));

        // Test bool_lit
        let bool_expr = bool_lit(true, span);
        assert!(matches!(bool_expr.kind, ExprKind::Literal(_)));
    }
}
