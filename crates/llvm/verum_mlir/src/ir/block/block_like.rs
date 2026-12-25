use super::{BlockArgument, BlockRef, TypeLike};
use crate::ir::operation::OperationLike;
use crate::{
    Error,
    ir::{Location, Operation, OperationRef, RegionRef, Type, Value},
};
use core::fmt::Display;
use verum_mlir_sys::{
    MlirBlock, mlirBlockAddArgument, mlirBlockAppendOwnedOperation, mlirBlockGetArgument,
    mlirBlockGetFirstOperation, mlirBlockGetNextInRegion, mlirBlockGetNumArguments,
    mlirBlockGetParentOperation, mlirBlockGetParentRegion, mlirBlockGetTerminator,
    mlirBlockInsertOwnedOperationAfter, mlirBlockInsertOwnedOperationBefore,
};

/// A borrowed block. Handles to its arguments and operations cannot outlive it.
///
/// ```compile_fail,E0597
/// use verum_mlir::ir::{Block, BlockLike, operation::OperationLike};
/// let first = {
///     let block = Block::new(&[]);
///     block.first_operation()
/// };
/// let _ = first.map(|op| op.result_count());
/// ```
///
/// ```compile_fail,E0515
/// use verum_mlir::ir::{Block, BlockLike, Operation, OperationRef};
/// fn escape<'c>(op: Operation<'c>) -> OperationRef<'c, 'c> {
///     let block = Block::new(&[]);
///     block.append_operation(op)
/// }
/// ```
pub trait BlockLike<'c, 'a>: crate::ir::sealed::Handle + Copy + Display + 'a {
    /// Converts a block into a raw object.
    fn to_raw(self) -> MlirBlock;

    /// Returns an argument at a position.
    fn argument(self, index: usize) -> Result<BlockArgument<'c, 'a>, Error> {
        unsafe {
            if index < self.argument_count() {
                Ok(BlockArgument::from_raw(mlirBlockGetArgument(
                    self.to_raw(),
                    index as isize,
                )))
            } else {
                Err(Error::PositionOutOfBounds {
                    name: "block argument",
                    value: self.to_string(),
                    index,
                })
            }
        }
    }

    /// Returns a number of arguments.
    fn argument_count(self) -> usize {
        unsafe { mlirBlockGetNumArguments(self.to_raw()) as usize }
    }

    /// Returns a reference to the first operation.
    fn first_operation(self) -> Option<OperationRef<'c, 'a>> {
        unsafe { OperationRef::from_option_raw(mlirBlockGetFirstOperation(self.to_raw())) }
    }

    /// Returns a reference to a terminator operation.
    fn terminator(self) -> Option<OperationRef<'c, 'a>> {
        unsafe { OperationRef::from_option_raw(mlirBlockGetTerminator(self.to_raw())) }
    }

    /// Returns a parent region. The returned reference borrows from the block's
    /// lifetime, though ideally the region lifetime would be tracked separately.
    fn parent_region(self) -> Option<RegionRef<'c, 'a>> {
        unsafe { RegionRef::from_option_raw(mlirBlockGetParentRegion(self.to_raw())) }
    }

    /// Returns a parent operation.
    fn parent_operation(self) -> Option<OperationRef<'c, 'a>> {
        unsafe { OperationRef::from_option_raw(mlirBlockGetParentOperation(self.to_raw())) }
    }

    /// Adds an argument.
    fn add_argument(self, r#type: Type<'c>, location: Location<'c>) -> Value<'c, 'a> {
        unsafe {
            Value::from_raw(mlirBlockAddArgument(
                self.to_raw(),
                r#type.to_raw(),
                location.to_raw(),
            ))
        }
    }

    /// Appends an operation.
    fn append_operation(self, operation: Operation<'c>) -> OperationRef<'c, 'a> {
        unsafe {
            let operation = operation.into_raw();

            mlirBlockAppendOwnedOperation(self.to_raw(), operation);

            OperationRef::from_raw(operation)
        }
    }

    /// Inserts at a zero-based position, including the end of the block.
    /// Returns the operation unchanged if the position exceeds the length.
    fn insert_operation(
        self,
        position: usize,
        operation: Operation<'c>,
    ) -> Result<OperationRef<'c, 'a>, Operation<'c>> {
        // MLIR's indexed insert also walks the block, but requires a valid
        // signed position. Find the anchor once and stop at the end of the list.
        let mut anchor = self.first_operation();
        for _ in 0..position {
            let Some(current) = anchor else {
                return Err(operation);
            };
            anchor = current.next_in_block();
        }

        match anchor {
            Some(anchor) => self.insert_operation_before(anchor, operation),
            None => Ok(self.append_operation(operation)),
        }
    }

    /// Inserts an operation after an anchor in this block.
    /// Returns the original operation if the anchor does not belong to this block.
    fn insert_operation_after(
        self,
        anchor: OperationRef<'c, 'a>,
        operation: Operation<'c>,
    ) -> Result<OperationRef<'c, 'a>, Operation<'c>> {
        let block = self.to_raw();
        if anchor.block().map(|parent| parent.to_raw().ptr) != Some(block.ptr) {
            return Err(operation);
        }

        // SAFETY: the anchor belongs to this block. Ownership transfers
        // before returning a reference bounded by the block borrow.
        unsafe {
            let raw = operation.into_raw();
            mlirBlockInsertOwnedOperationAfter(block, anchor.to_raw(), raw);
            Ok(OperationRef::from_raw(raw))
        }
    }

    /// Inserts an operation before an anchor in this block.
    /// Returns the original operation if the anchor does not belong to this block.
    fn insert_operation_before(
        self,
        anchor: OperationRef<'c, 'a>,
        operation: Operation<'c>,
    ) -> Result<OperationRef<'c, 'a>, Operation<'c>> {
        let block = self.to_raw();
        if anchor.block().map(|parent| parent.to_raw().ptr) != Some(block.ptr) {
            return Err(operation);
        }

        // SAFETY: the anchor belongs to this block. Ownership transfers
        // before returning a reference bounded by the block borrow.
        unsafe {
            let raw = operation.into_raw();
            mlirBlockInsertOwnedOperationBefore(block, anchor.to_raw(), raw);
            Ok(OperationRef::from_raw(raw))
        }
    }

    /// Returns a next block in a region.
    fn next_in_region(self) -> Option<BlockRef<'c, 'a>> {
        unsafe { BlockRef::from_option_raw(mlirBlockGetNextInRegion(self.to_raw())) }
    }
}
