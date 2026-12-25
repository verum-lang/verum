use super::Operation;
use crate::{
    Error,
    ir::{
        Attribute, AttributeLike, Block, Identifier, Location, Region, Type, TypeLike, Value,
        ValueLike,
    },
    string_ref::StringRef,
};
use smallvec::SmallVec;
use verum_mlir_sys::{
    MlirBlock, MlirIdentifier, MlirNamedAttribute, MlirValue, mlirIdentifierGet, mlirIdentifierStr,
    mlirLocationGetContext, mlirNamedAttributeGet, mlirOperationCreate,
    mlirOperationStateAddAttributes, mlirOperationStateAddOperands,
    mlirOperationStateAddOwnedRegions, mlirOperationStateAddResults,
    mlirOperationStateAddSuccessors, mlirOperationStateEnableResultTypeInference,
    mlirOperationStateGet,
};

/// An operation builder. All pending regions remain owned by this builder
/// until construction. Dropping it without building releases them normally.
pub struct OperationBuilder<'c> {
    name: MlirIdentifier,
    location: Location<'c>,
    results: SmallVec<[Type<'c>; 2]>,
    operands: SmallVec<[MlirValue; 2]>,
    regions: SmallVec<[Region<'c>; 2]>,
    successors: SmallVec<[MlirBlock; 2]>,
    attributes: SmallVec<[MlirNamedAttribute; 2]>,
    infer_results: bool,
    foreign_input: Option<&'static str>,
}

impl<'c> OperationBuilder<'c> {
    /// Creates an operation builder.
    pub fn new(name: &str, location: Location<'c>) -> Self {
        // SAFETY: intern the spelling while the caller's buffer is still
        // live. The location's context then owns the identifier for 'c.
        let name = unsafe {
            let context = mlirLocationGetContext(location.to_raw());
            mlirIdentifierGet(context, StringRef::new(name).to_raw())
        };
        Self {
            name,
            location,
            results: SmallVec::new(),
            operands: SmallVec::new(),
            regions: SmallVec::new(),
            successors: SmallVec::new(),
            attributes: SmallVec::new(),
            infer_results: false,
            foreign_input: None,
        }
    }

    /// Adds results.
    pub fn add_results(mut self, results: &[Type<'c>]) -> Self {
        let owner = self.location.context();
        if results.iter().any(|ty| ty.context() != owner) {
            self.foreign_input.get_or_insert("operation result type");
            return self;
        }
        self.results.extend_from_slice(results);
        self
    }

    /// Adds non-owning operands. The defining operations or blocks must
    /// remain live while the builder or its operation uses these values.
    pub fn add_operands(mut self, operands: &[Value<'c, '_>]) -> Self {
        // Inspect the type while the borrowed SSA value is available.
        let owner = self.location.context();
        if operands
            .iter()
            .any(|value| value.r#type().context() != owner)
        {
            self.foreign_input.get_or_insert("operation operand");
            return self;
        }
        self.operands.extend(operands.iter().map(ValueLike::to_raw));
        self
    }

    /// Adds regions.
    pub fn add_regions<const N: usize>(mut self, regions: [Region<'c>; N]) -> Self {
        self.regions.extend(regions);
        self
    }

    /// Adds regions in a [`Vec`](std::vec::Vec).
    pub fn add_regions_vec(mut self, regions: Vec<Region<'c>>) -> Self {
        if self.regions.is_empty() {
            self.regions = SmallVec::from_vec(regions);
        } else {
            self.regions.extend(regions);
        }
        self
    }

    /// Adds non-owning successor edges.
    ///
    /// # Safety
    ///
    /// Keep each block alive while the builder or any resulting operation
    /// references it. Sharing an MLIR context does not keep a block alive.
    ///
    /// ```compile_fail,E0133
    /// use verum_mlir::ir::{Block, operation::OperationBuilder};
    /// fn dangling(builder: OperationBuilder<'_>) {
    ///     let _ = builder.add_successors(&[&Block::new(&[])]);
    /// }
    /// ```
    pub unsafe fn add_successors(mut self, successors: &[&Block<'c>]) -> Self {
        self.successors
            .extend(successors.iter().map(|block| block.to_raw()));
        self
    }

    /// Adds attributes.
    pub fn add_attributes(mut self, attributes: &[(Identifier<'c>, Attribute<'c>)]) -> Self {
        let owner = self.location.context();
        if attributes
            .iter()
            .any(|(key, value)| key.context() != owner || value.context() != owner)
        {
            self.foreign_input.get_or_insert("operation attribute");
            return self;
        }
        self.attributes
            .extend(attributes.iter().map(|(identifier, attribute)| {
                // SAFETY: both handles belong to live contexts and are copied by value.
                unsafe { mlirNamedAttributeGet(identifier.to_raw(), attribute.to_raw()) }
            }));
        self
    }

    /// Enables result type inference.
    pub fn enable_result_type_inference(mut self) -> Self {
        self.infer_results = true;
        self
    }

    /// Builds an operation. Explicit results and result type inference
    /// are mutually exclusive in the MLIR C API.
    pub fn build(mut self) -> Result<Operation<'c>, Error> {
        if let Some(item) = self.foreign_input {
            return Err(Error::ContextMismatch(item));
        }
        if self.infer_results && !self.results.is_empty() {
            return Err(Error::OperationBuild);
        }

        // MLIR has no public destructor for a partially built state. Create
        // it only here, after validation. Batch each nonempty list once.
        // SAFETY: handles are contiguous and Type and Region are transparent
        // over their C handles. The state copies all the arrays, and create
        // consumes the state even when result inference fails.
        unsafe {
            let mut state =
                mlirOperationStateGet(mlirIdentifierStr(self.name), self.location.to_raw());
            if !self.results.is_empty() {
                mlirOperationStateAddResults(
                    &mut state,
                    self.results.len() as isize,
                    self.results.as_ptr().cast(),
                );
            }
            if !self.operands.is_empty() {
                mlirOperationStateAddOperands(
                    &mut state,
                    self.operands.len() as isize,
                    self.operands.as_ptr(),
                );
            }
            if !self.successors.is_empty() {
                mlirOperationStateAddSuccessors(
                    &mut state,
                    self.successors.len() as isize,
                    self.successors.as_ptr(),
                );
            }
            if !self.attributes.is_empty() {
                mlirOperationStateAddAttributes(
                    &mut state,
                    self.attributes.len() as isize,
                    self.attributes.as_ptr(),
                );
            }
            if self.infer_results {
                mlirOperationStateEnableResultTypeInference(&mut state);
            }
            if !self.regions.is_empty() {
                mlirOperationStateAddOwnedRegions(
                    &mut state,
                    self.regions.len() as isize,
                    self.regions.as_ptr().cast(),
                );
                // MLIR now owns the regions. Rust still releases the array storage.
                self.regions.set_len(0);
            }
            Operation::from_option_raw(mlirOperationCreate(&mut state)).ok_or(Error::OperationBuild)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ir::{Block, ValueLike, block::BlockLike, operation::OperationLike},
        test::create_test_context,
    };

    #[test]
    fn new() {
        let context = create_test_context();
        context.set_allow_unregistered_dialects(true);

        OperationBuilder::new("foo", Location::unknown(&context))
            .build()
            .unwrap();
    }

    #[test]
    fn add_operands() {
        let context = create_test_context();
        context.set_allow_unregistered_dialects(true);

        let location = Location::unknown(&context);
        let r#type = Type::index(&context);
        let block = Block::new(&[(r#type, location)]);
        let argument = block.argument(0).unwrap().into();

        OperationBuilder::new("foo", Location::unknown(&context))
            .add_operands(&[argument])
            .build()
            .unwrap();
    }

    #[test]
    fn add_results() {
        let context = create_test_context();
        context.set_allow_unregistered_dialects(true);

        OperationBuilder::new("foo", Location::unknown(&context))
            .add_results(&[Type::parse(&context, "i1").unwrap()])
            .build()
            .unwrap();
    }

    #[test]
    fn add_regions() {
        let context = create_test_context();
        context.set_allow_unregistered_dialects(true);

        OperationBuilder::new("foo", Location::unknown(&context))
            .add_regions([Region::new()])
            .build()
            .unwrap();
    }

    #[test]
    fn add_successors() {
        let context = create_test_context();
        context.set_allow_unregistered_dialects(true);

        let destination = Block::new(&[]);
        let builder = OperationBuilder::new("foo", Location::unknown(&context));
        // SAFETY: the operation is destroyed before the destination.
        let op = unsafe { builder.add_successors(&[&destination]) }
            .build()
            .unwrap();
        assert_eq!(op.successor_count(), 1);
        assert_eq!(&*op.successor(0).unwrap(), &destination);
    }

    #[test]
    fn add_attributes() {
        let context = create_test_context();
        context.set_allow_unregistered_dialects(true);

        OperationBuilder::new("foo", Location::unknown(&context))
            .add_attributes(&[(
                Identifier::new(&context, "foo"),
                Attribute::parse(&context, "unit").unwrap(),
            )])
            .build()
            .unwrap();
    }

    #[test]
    fn enable_result_type_inference() {
        let context = create_test_context();
        context.set_allow_unregistered_dialects(true);

        let location = Location::unknown(&context);
        let r#type = Type::index(&context);
        let block = Block::new(&[(r#type, location)]);
        let argument = block.argument(0).unwrap().into();

        assert_eq!(
            OperationBuilder::new("arith.addi", location)
                .add_operands(&[argument, argument])
                .enable_result_type_inference()
                .build()
                .unwrap()
                .result(0)
                .unwrap()
                .r#type(),
            r#type,
        );
    }
}
