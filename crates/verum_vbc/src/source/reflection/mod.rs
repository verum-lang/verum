//! Syntactic reflection records shared by derive expansion and semantic reflection.

pub mod field_info;
pub mod type_kind;
pub mod variant_info;

pub use field_info::FieldInfo;
pub use type_kind::VariantKind;
pub use variant_info::VariantInfo;
