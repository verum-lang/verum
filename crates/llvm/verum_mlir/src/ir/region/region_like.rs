use crate::ir::{Block, BlockLike, BlockRef};
use verum_mlir_sys::{
    MlirRegion, mlirRegionAppendOwnedBlock, mlirRegionGetFirstBlock,
    mlirRegionInsertOwnedBlockAfter, mlirRegionInsertOwnedBlockBefore,
};

/// A borrowed region. Blocks obtained through it cannot outlive the owner.
///
/// ```compile_fail,E0597
/// use verum_mlir::ir::{Block, BlockLike, Region, RegionLike};
/// let block = {
///     let region = Region::new();
///     region.append_block(Block::new(&[]))
/// };
/// let _ = block.argument_count();
/// ```
///
/// ```compile_fail,E0515
/// use verum_mlir::ir::{BlockRef, Region, RegionLike};
/// fn dangling<'c>() -> Option<BlockRef<'c, 'c>> {
///     let region = Region::new();
///     region.first_block()
/// }
/// ```
pub trait RegionLike<'c, 'a>: crate::ir::sealed::Handle + Copy + 'a {
    /// Converts a region into a raw object.
    fn to_raw(self) -> MlirRegion;

    /// Returns the first block in a region.
    fn first_block(self) -> Option<BlockRef<'c, 'a>> {
        // SAFETY: the borrowed region keeps its blocks alive for 'a.
        unsafe {
            let block = mlirRegionGetFirstBlock(self.to_raw());

            if block.ptr.is_null() {
                None
            } else {
                Some(BlockRef::from_raw(block))
            }
        }
    }

    /// Inserts a block after an anchor in this region.
    /// Returns the original block if the anchor does not belong to this region.
    fn insert_block_after(
        self,
        anchor: BlockRef<'c, 'a>,
        block: Block<'c>,
    ) -> Result<BlockRef<'c, 'a>, Block<'c>> {
        let region = self.to_raw();
        if anchor.parent_region().map(|parent| parent.to_raw().ptr) != Some(region.ptr) {
            return Err(block);
        }

        // SAFETY: the anchor belongs to this region. Ownership transfers
        // before returning a reference bounded by the region borrow.
        unsafe {
            let raw = block.into_raw();
            mlirRegionInsertOwnedBlockAfter(region, anchor.to_raw(), raw);
            Ok(BlockRef::from_raw(raw))
        }
    }

    /// Inserts a block before an anchor in this region.
    /// Returns the original block if the anchor does not belong to this region.
    fn insert_block_before(
        self,
        anchor: BlockRef<'c, 'a>,
        block: Block<'c>,
    ) -> Result<BlockRef<'c, 'a>, Block<'c>> {
        let region = self.to_raw();
        if anchor.parent_region().map(|parent| parent.to_raw().ptr) != Some(region.ptr) {
            return Err(block);
        }

        // SAFETY: the anchor belongs to this region. Ownership transfers
        // before returning a reference bounded by the region borrow.
        unsafe {
            let raw = block.into_raw();
            mlirRegionInsertOwnedBlockBefore(region, anchor.to_raw(), raw);
            Ok(BlockRef::from_raw(raw))
        }
    }

    /// Appends a block.
    fn append_block(self, block: Block<'c>) -> BlockRef<'c, 'a> {
        // SAFETY: ownership transfers to the region before returning a
        // reference bounded by the region borrow.
        unsafe {
            let raw = block.into_raw();
            mlirRegionAppendOwnedBlock(self.to_raw(), raw);
            BlockRef::from_raw(raw)
        }
    }
}
