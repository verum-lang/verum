//! IR objects and builders.

mod affine_map;
pub mod attribute;
pub mod block;
mod identifier;
mod location;
mod module;
pub mod operation;
mod region;
pub mod r#type;
mod value;

// Safe default methods dereference handles returned by to_raw(). Only
// wrappers with a checked owner lifetime may supply these handles.
mod sealed {
    pub trait Handle {}
    impl Handle for &super::Block<'_> {}
    impl Handle for super::BlockRef<'_, '_> {}
    impl Handle for &super::Region<'_> {}
    impl Handle for super::RegionRef<'_, '_> {}
    impl Handle for &super::Operation<'_> {}
    impl Handle for super::Operation<'_> {}
    impl Handle for super::OperationRef<'_, '_> {}
    impl Handle for super::operation::OperationRefMut<'_, '_> {}
}

pub use self::{
    affine_map::AffineMap,
    attribute::{Attribute, AttributeLike},
    block::{Block, BlockLike, BlockRef},
    identifier::Identifier,
    location::Location,
    module::Module,
    operation::{Operation, OperationRef},
    region::{Region, RegionLike, RegionRef},
    r#type::{ShapedTypeLike, Type, TypeLike},
    value::{Value, ValueLike},
};
