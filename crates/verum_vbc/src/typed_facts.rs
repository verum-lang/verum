#![allow(missing_docs)]
//! Neutral, non-cyclic typed execution facts owned by `verum_vbc` (Track 3).
//!
//! Architectural invariant: `verum_types` depends on `verum_vbc`, so `verum_vbc`
//! MUST NEVER depend on `verum_types`. Instead, `verum_compiler` lowers checked
//! type and ownership evidence from `verum_types` / `verum_cbgr` into this
//! crate-owned representation and validates it against the linked [`VbcModule`].
//!
//! Execution engines (typed region compiler, narrow-channel dispatch, future
//! JIT/specialized interpreter) consume ONLY verified [`TypedExecutionFacts`]
//! rather than reverse-engineering semantics from untyped bytecode patterns.

use crate::module::{FunctionId, VbcModule};
use crate::types::TypeId;
use verum_common::{List, Map, Text};

/// Magic bytes for a serialized [`TypedExecutionFacts`] sidecar: `"VBTF"`.
pub const TYPED_FACTS_MAGIC: [u8; 4] = *b"VBTF";
/// Binary wire format version of [`TypedExecutionFacts`].
pub const TYPED_FACTS_VERSION: u16 = 1;
/// Hard ceiling on function fact entries for bounded decoding.
pub const MAX_TYPED_FACT_FUNCTIONS: usize = 262_144;

/// Physical/semantic value representation proven by the type checker.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ValueRep {
    /// General NaN-boxed `Value` carrier (polymorphic or unknown representation).
    TaggedValue,
    /// Proven 64-bit signed integer (eligible for unboxed register slot).
    UnboxedI64,
    /// Proven IEEE-754 64-bit float (eligible for unboxed FP register slot).
    UnboxedF64,
    /// Proven boolean (`0` / `1`).
    UnboxedBool,
    /// Proven read-only byte slice view (`&[Byte]`).
    ByteSliceRef,
    /// Proven concrete heap object of a known `TypeId`.
    HeapObject(TypeId),
}

/// Ownership / escape discipline proven across a parameter or return boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum OwnershipFact {
    /// Borrowed reference; callee does not retire storage.
    Borrowed = 0,
    /// Uniquely owned value transferred into callee / out to caller.
    UniqueOwned = 1,
    /// Reference-counted shared handle.
    Shared = 2,
    /// May escape into ambient heap or global state.
    Escaped = 3,
}

impl OwnershipFact {
    fn from_u8(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::Borrowed),
            1 => Some(Self::UniqueOwned),
            2 => Some(Self::Shared),
            3 => Some(Self::Escaped),
            _ => None,
        }
    }
}

/// Checked execution summary for one VBC function, bound to its exact bytecode digest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionExecutionFact {
    pub function_id: FunctionId,
    pub param_reps: List<ValueRep>,
    pub param_ownership: List<OwnershipFact>,
    pub return_rep: ValueRep,
    pub return_ownership: OwnershipFact,
    /// True iff proven allocation-free and side-effect-free.
    pub pure_no_alloc: bool,
    /// True iff the function may raise a VBC exception or panic.
    pub may_throw: bool,
    /// BLAKE3 digest of the function's VBC bytecode slice at fact-generation time.
    pub bytecode_digest: [u8; 32],
}

/// Validation or decoding errors for [`TypedExecutionFacts`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypedFactsError {
    MalformedWire(Text),
    DuplicateFunction(FunctionId),
    FunctionNotFound(FunctionId),
    ArityMismatch {
        function_id: FunctionId,
        expected: usize,
        actual: usize,
    },
    OwnershipLengthMismatch {
        function_id: FunctionId,
        reps: usize,
        ownership: usize,
    },
    BytecodeDigestMismatch(FunctionId),
}

impl std::fmt::Display for TypedFactsError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MalformedWire(msg) => write!(f, "malformed VBTF typed facts: {msg}"),
            Self::DuplicateFunction(fid) => {
                write!(f, "duplicate TypedExecutionFacts for FunctionId({})", fid.0)
            }
            Self::FunctionNotFound(fid) => {
                write!(f, "TypedExecutionFacts references unknown FunctionId({})", fid.0)
            }
            Self::ArityMismatch {
                function_id,
                expected,
                actual,
            } => write!(
                f,
                "FunctionId({}) parameter count mismatch: module has {expected}, facts have {actual}",
                function_id.0
            ),
            Self::OwnershipLengthMismatch {
                function_id,
                reps,
                ownership,
            } => write!(
                f,
                "FunctionId({}) param_reps ({reps}) != param_ownership ({ownership})",
                function_id.0
            ),
            Self::BytecodeDigestMismatch(fid) => write!(
                f,
                "TypedExecutionFacts bytecode digest mismatch for FunctionId({})",
                fid.0
            ),
        }
    }
}

impl std::error::Error for TypedFactsError {}

/// Verified table of compiler-supplied typed execution facts for one [`VbcModule`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TypedExecutionFacts {
    facts: Map<FunctionId, FunctionExecutionFact>,
}

impl FunctionExecutionFact {
    /// Check an exact body binding. The descriptor comes from the same
    /// immutable module. Native eligibility is a separate decision.
    pub(crate) fn verify_binding(
        &self,
        module: &VbcModule,
        desc: &crate::module::FunctionDescriptor,
    ) -> Result<(), TypedFactsError> {
        let fid = self.function_id;
        if self.param_reps.len() != self.param_ownership.len() {
            return Err(TypedFactsError::OwnershipLengthMismatch {
                function_id: fid,
                reps: self.param_reps.len(),
                ownership: self.param_ownership.len(),
            });
        }
        if desc.params.len() != self.param_reps.len() {
            return Err(TypedFactsError::ArityMismatch {
                function_id: fid,
                expected: desc.params.len(),
                actual: self.param_reps.len(),
            });
        }
        let actual_digest = TypedExecutionFacts::function_bytecode_digest(module, fid)?;
        if actual_digest != self.bytecode_digest {
            return Err(TypedFactsError::BytecodeDigestMismatch(fid));
        }
        Ok(())
    }
}

impl TypedExecutionFacts {
    pub fn new() -> Self {
        Self::default()
    }

    /// Compute the canonical BLAKE3 digest of `function_id`'s bytecode inside `module`.
    pub fn function_bytecode_digest(
        module: &VbcModule,
        function_id: FunctionId,
    ) -> Result<[u8; 32], TypedFactsError> {
        let desc = module
            .get_function(function_id)
            .ok_or(TypedFactsError::FunctionNotFound(function_id))?;
        let start = desc.bytecode_offset as usize;
        let end = start
            .checked_add(desc.bytecode_length as usize)
            .ok_or(TypedFactsError::FunctionNotFound(function_id))?;
        let slice = module
            .bytecode
            .get(start..end)
            .ok_or(TypedFactsError::FunctionNotFound(function_id))?;
        Ok(*blake3::hash(slice).as_bytes())
    }

    /// Insert a fact entry, rejecting duplicates and mismatched param vectors.
    pub fn insert(&mut self, fact: FunctionExecutionFact) -> Result<(), TypedFactsError> {
        if fact.param_reps.len() != fact.param_ownership.len() {
            return Err(TypedFactsError::OwnershipLengthMismatch {
                function_id: fact.function_id,
                reps: fact.param_reps.len(),
                ownership: fact.param_ownership.len(),
            });
        }
        if self.facts.contains_key(&fact.function_id) {
            return Err(TypedFactsError::DuplicateFunction(fact.function_id));
        }
        self.facts.insert(fact.function_id, fact);
        Ok(())
    }

    /// Look up the verified execution fact for `function_id`.
    #[inline]
    pub fn get(&self, function_id: FunctionId) -> Option<&FunctionExecutionFact> {
        self.facts.get(&function_id)
    }

    /// Number of functions carrying typed execution facts.
    #[inline]
    pub fn len(&self) -> usize {
        self.facts.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.facts.is_empty()
    }

    /// Fail-closed validation against a loaded [`VbcModule`]: verifies every
    /// entry's function existence, parameter arity, and exact bytecode digest.
    pub fn verify_against(&self, module: &VbcModule) -> Result<(), TypedFactsError> {
        for (&fid, fact) in &self.facts {
            let desc = module
                .get_function(fid)
                .ok_or(TypedFactsError::FunctionNotFound(fid))?;
            fact.verify_binding(module, desc)?;
        }
        Ok(())
    }

    fn encode_rep(rep: ValueRep, out: &mut Vec<u8>) {
        match rep {
            ValueRep::TaggedValue => out.push(0),
            ValueRep::UnboxedI64 => out.push(1),
            ValueRep::UnboxedF64 => out.push(2),
            ValueRep::UnboxedBool => out.push(3),
            ValueRep::ByteSliceRef => out.push(4),
            ValueRep::HeapObject(tid) => {
                out.push(5);
                out.extend_from_slice(&tid.0.to_le_bytes());
            }
        }
    }

    fn decode_rep(bytes: &[u8], cursor: &mut usize) -> Result<ValueRep, TypedFactsError> {
        let tag = *bytes
            .get(*cursor)
            .ok_or_else(|| TypedFactsError::MalformedWire("EOF reading ValueRep".into()))?;
        *cursor += 1;
        match tag {
            0 => Ok(ValueRep::TaggedValue),
            1 => Ok(ValueRep::UnboxedI64),
            2 => Ok(ValueRep::UnboxedF64),
            3 => Ok(ValueRep::UnboxedBool),
            4 => Ok(ValueRep::ByteSliceRef),
            5 => {
                let end = cursor
                    .checked_add(4)
                    .ok_or_else(|| TypedFactsError::MalformedWire("offset overflow".into()))?;
                let raw = bytes
                    .get(*cursor..end)
                    .ok_or_else(|| TypedFactsError::MalformedWire("EOF reading TypeId".into()))?;
                *cursor = end;
                Ok(ValueRep::HeapObject(TypeId(u32::from_le_bytes(
                    raw.try_into().unwrap(),
                ))))
            }
            _ => Err(TypedFactsError::MalformedWire(
                format!("unknown ValueRep tag {tag}").into(),
            )),
        }
    }

    /// Deterministic binary serialization sorted by `FunctionId`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut sorted: Vec<&FunctionExecutionFact> = self.facts.values().collect();
        sorted.sort_by_key(|f| f.function_id.0);
        let mut out = Vec::new();
        out.extend_from_slice(&TYPED_FACTS_MAGIC);
        out.extend_from_slice(&TYPED_FACTS_VERSION.to_le_bytes());
        out.extend_from_slice(&(sorted.len() as u32).to_le_bytes());
        for f in sorted {
            out.extend_from_slice(&f.function_id.0.to_le_bytes());
            out.extend_from_slice(&(f.param_reps.len() as u16).to_le_bytes());
            for &rep in &f.param_reps {
                Self::encode_rep(rep, &mut out);
            }
            for &own in &f.param_ownership {
                out.push(own as u8);
            }
            Self::encode_rep(f.return_rep, &mut out);
            out.push(f.return_ownership as u8);
            let flags = (u8::from(f.pure_no_alloc)) | (u8::from(f.may_throw) << 1);
            out.push(flags);
            out.extend_from_slice(&f.bytecode_digest);
        }
        out
    }

    /// Bounded fail-closed deserialization of [`TypedExecutionFacts`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, TypedFactsError> {
        let mut cursor = 0usize;
        let take = |cursor: &mut usize, n: usize| -> Result<&[u8], TypedFactsError> {
            let end = cursor
                .checked_add(n)
                .ok_or_else(|| TypedFactsError::MalformedWire("offset overflow".into()))?;
            let slice = bytes
                .get(*cursor..end)
                .ok_or_else(|| TypedFactsError::MalformedWire("unexpected EOF".into()))?;
            *cursor = end;
            Ok(slice)
        };
        if take(&mut cursor, 4)? != TYPED_FACTS_MAGIC {
            return Err(TypedFactsError::MalformedWire("invalid VBTF magic".into()));
        }
        let ver = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap());
        if ver != TYPED_FACTS_VERSION {
            return Err(TypedFactsError::MalformedWire(
                format!("unsupported VBTF version {ver}").into(),
            ));
        }
        let count = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap()) as usize;
        if count > MAX_TYPED_FACT_FUNCTIONS {
            return Err(TypedFactsError::MalformedWire(
                "function fact count exceeds limit".into(),
            ));
        }
        let mut table = Self::new();
        for _ in 0..count {
            let function_id =
                FunctionId(u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap()));
            let arity = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap()) as usize;
            let mut param_reps = List::new();
            for _ in 0..arity {
                param_reps.push(Self::decode_rep(bytes, &mut cursor)?);
            }
            let mut param_ownership = List::new();
            for &b in take(&mut cursor, arity)? {
                let own = OwnershipFact::from_u8(b).ok_or_else(|| {
                    TypedFactsError::MalformedWire(format!("invalid OwnershipFact {b}").into())
                })?;
                param_ownership.push(own);
            }
            let return_rep = Self::decode_rep(bytes, &mut cursor)?;
            let return_ownership = OwnershipFact::from_u8(take(&mut cursor, 1)?[0]).ok_or_else(
                || TypedFactsError::MalformedWire("invalid return OwnershipFact".into()),
            )?;
            let flags = take(&mut cursor, 1)?[0];
            if flags & !0b11 != 0 {
                return Err(TypedFactsError::MalformedWire(
                    "unknown TypedExecutionFacts flag bits".into(),
                ));
            }
            let mut bytecode_digest = [0u8; 32];
            bytecode_digest.copy_from_slice(take(&mut cursor, 32)?);
            table.insert(FunctionExecutionFact {
                function_id,
                param_reps,
                param_ownership,
                return_rep,
                return_ownership,
                pure_no_alloc: (flags & 0b01) != 0,
                may_throw: (flags & 0b10) != 0,
                bytecode_digest,
            })?;
        }
        if cursor != bytes.len() {
            return Err(TypedFactsError::MalformedWire(
                "trailing bytes after VBTF payload".into(),
            ));
        }
        Ok(table)
    }

    /// Derive conservative, digest-bound [`TypedExecutionFacts`] for every
    /// eligible concrete function in a linked executable [`VbcModule`] (T6604).
    ///
    /// Purely consumes declaration-owned `FunctionDescriptor` types and
    /// canonical VBC bytecode decoding (preserving the non-cyclic `verum_vbc`
    /// boundary with `verum_types`). Generic, closure, generator, context-using,
    /// intrinsic, and body-less stub functions are omitted.
    pub fn derive_for_module(module: &VbcModule) -> Self {
        use crate::bytecode::decode_instruction;
        use crate::instruction::{BinaryIntOp, Instruction};
        use crate::module::Constant;
        use crate::types::{Mutability, TypeRef};

        fn classify_type_ref(ty: &TypeRef) -> (ValueRep, OwnershipFact) {
            match ty {
                TypeRef::Concrete(id) if *id == TypeId::INT => {
                    (ValueRep::UnboxedI64, OwnershipFact::UniqueOwned)
                }
                TypeRef::Concrete(id) if *id == TypeId::FLOAT => {
                    (ValueRep::UnboxedF64, OwnershipFact::UniqueOwned)
                }
                TypeRef::Concrete(id) if *id == TypeId::BOOL => {
                    (ValueRep::UnboxedBool, OwnershipFact::UniqueOwned)
                }
                TypeRef::Concrete(id) if *id == TypeId::UNIT => {
                    (ValueRep::TaggedValue, OwnershipFact::UniqueOwned)
                }
                TypeRef::Concrete(id) if *id == TypeId::BYTE_SLICE => {
                    (ValueRep::ByteSliceRef, OwnershipFact::Borrowed)
                }
                TypeRef::Reference {
                    inner,
                    mutability: Mutability::Immutable,
                    ..
                } => match inner.as_ref() {
                    TypeRef::Slice(elem) if matches!(elem.as_ref(), TypeRef::Concrete(id) if *id == TypeId::U8) => {
                        (ValueRep::ByteSliceRef, OwnershipFact::Borrowed)
                    }
                    _ => (ValueRep::TaggedValue, OwnershipFact::Borrowed),
                },
                TypeRef::Reference { .. } => (ValueRep::TaggedValue, OwnershipFact::Borrowed),
                TypeRef::Concrete(id) if id.0 >= TypeId::FIRST_USER => {
                    (ValueRep::HeapObject(*id), OwnershipFact::Escaped)
                }
                _ => (ValueRep::TaggedValue, OwnershipFact::Escaped),
            }
        }

        fn is_trivial_scalar_type(ty: &TypeRef) -> bool {
            matches!(
                ty,
                TypeRef::Concrete(id)
                    if *id == TypeId::INT
                        || *id == TypeId::FLOAT
                        || *id == TypeId::BOOL
                        || *id == TypeId::UNIT
            )
        }

        #[derive(Clone, Copy, PartialEq, Eq)]
        struct CallProperties {
            pure_no_alloc: bool,
            may_throw: bool,
        }

        impl CallProperties {
            const UNKNOWN: Self = Self {
                pure_no_alloc: false,
                may_throw: true,
            };

            fn inherit(&mut self, callee: Self) {
                self.pure_no_alloc &= callee.pure_no_alloc;
                self.may_throw |= callee.may_throw;
            }
        }

        #[derive(Clone, Copy)]
        enum Visit {
            Omitted,
            Fresh,
            Active(u32),
            Done(CallProperties),
        }

        struct Frame {
            function: u32,
            low: u32,
            cursor: u32,
            properties: CallProperties,
        }

        fn enter(function: u32, active: &mut List<u32>, state: &mut [Visit]) -> Frame {
            // Only distinct, eligible FunctionIds enter. Before pushing one
            // more, at most u32::MAX other IDs can be on the stack.
            let low = u32::try_from(active.len()).expect("active FunctionId index");
            state[function as usize] = Visit::Active(low);
            active.push(function);
            Frame {
                function,
                low,
                cursor: 0,
                properties: CallProperties {
                    pure_no_alloc: true,
                    may_throw: false,
                },
            }
        }

        // Suspend only for a previously unseen function. Calls to open
        // or closed functions keep the same body slice and local cursor.
        fn next_child(module: &VbcModule, state: &[Visit], frame: &mut Frame) -> Option<u32> {
            let desc = &module.functions[frame.function as usize];
            let start = desc.bytecode_offset as usize;
            let body = &module.bytecode[start..start + desc.bytecode_length as usize];
            let mut cursor = frame.cursor as usize;
            while cursor < body.len() && frame.properties != CallProperties::UNKNOWN {
                let Ok(instr) = decode_instruction(body, &mut cursor) else {
                    frame.properties = CallProperties::UNKNOWN;
                    break;
                };
                match &instr {
                    Instruction::Nop
                    | Instruction::Mov { .. }
                    | Instruction::LoadI { .. }
                    | Instruction::LoadSmallI { .. }
                    | Instruction::LoadF { .. }
                    | Instruction::LoadTrue { .. }
                    | Instruction::LoadFalse { .. }
                    | Instruction::LoadUnit { .. }
                    | Instruction::Not { .. }
                    | Instruction::UnaryI { .. }
                    | Instruction::BinaryF { .. }
                    | Instruction::UnaryF { .. }
                    | Instruction::Bitwise { .. }
                    | Instruction::CmpI { .. }
                    | Instruction::CmpF { .. }
                    | Instruction::CvtIF { .. }
                    | Instruction::CvtFI { .. }
                    | Instruction::CvtBI { .. }
                    | Instruction::Jmp { .. }
                    | Instruction::JmpIf { .. }
                    | Instruction::JmpNot { .. }
                    | Instruction::JmpCmp { .. }
                    | Instruction::Ret { .. }
                    | Instruction::RetV => {}
                    Instruction::MathExtended { sub_op, operands }
                        if crate::jit::verify::decode_pure_unary_math_f64(*sub_op, operands)
                            .is_some() => {}
                    Instruction::BinaryI { op, .. } => {
                        if matches!(op, BinaryIntOp::Div | BinaryIntOp::Mod) {
                            frame.properties.may_throw = true;
                        }
                    }
                    Instruction::LoadK { const_id, .. } => {
                        match module.constants.get(*const_id as usize) {
                            Some(Constant::Int(_) | Constant::Float(_)) => {}
                            _ => {
                                frame.properties.pure_no_alloc = false;
                            }
                        }
                    }
                    Instruction::DropTyped { type_ref, .. }
                    | Instruction::CloneTyped { type_ref, .. } => {
                        if !is_trivial_scalar_type(type_ref) {
                            frame.properties = CallProperties::UNKNOWN;
                        }
                    }
                    Instruction::Call { func_id, .. } => {
                        match state.get(*func_id as usize).copied() {
                            Some(Visit::Fresh) => {
                                // Cursor is relative to a checked u32-length body.
                                frame.cursor = u32::try_from(cursor).expect("body cursor");
                                return Some(*func_id);
                            }
                            Some(Visit::Active(index)) => frame.low = frame.low.min(index),
                            Some(Visit::Done(summary)) => frame.properties.inherit(summary),
                            Some(Visit::Omitted) | None => {
                                frame.properties = CallProperties::UNKNOWN
                            }
                        }
                    }
                    _ => {
                        frame.properties = CallProperties::UNKNOWN;
                    }
                }
            }
            None
        }

        let mut state = List::from_elem(Visit::Omitted, module.functions.len());
        for (idx, desc) in module.functions.iter().enumerate() {
            if desc.id.0 as usize != idx
                || desc.func_id_base != 0
                || desc.bytecode_length == 0
                || desc.is_generic
                || !desc.type_params.is_empty()
                || desc.invocation_type_params != 0
                || desc.closure_capture_count.is_some()
                || desc.is_generator
                || !desc.contexts.is_empty()
                || desc.requires_intrinsic_implementation()
            {
                continue;
            }
            let start = desc.bytecode_offset as usize;
            let Some(end) = start.checked_add(desc.bytecode_length as usize) else {
                continue;
            };
            if end <= module.bytecode.len() {
                state[idx] = Visit::Fresh;
            }
        }

        // Iterative Tarjan traversal. Stack positions order only open
        // vertices and can be reused once a component closes. A suspended
        // caller holds its decoder position, never an adjacency list.
        let mut active = List::new();
        let mut frames = List::new();
        for (idx, desc) in module.functions.iter().enumerate() {
            if !matches!(state[idx], Visit::Fresh) {
                continue;
            }
            let mut frame = enter(desc.id.0, &mut active, &mut state);
            loop {
                if let Some(target) = next_child(module, &state, &mut frame) {
                    frames.push(frame);
                    frame = enter(target, &mut active, &mut state);
                    continue;
                }

                let root = frame.low as usize;
                if active[root] == frame.function {
                    // Every member reaches the entire component. Its local
                    // restrictions and those of closed callees have already
                    // flowed up the DFS tree into this one summary.
                    for &member in &active.as_slice()[root..] {
                        state[member as usize] = Visit::Done(frame.properties);
                    }
                    active.truncate(root);
                }
                let Some(mut parent) = frames.pop() else {
                    break;
                };
                // Closed children have a higher index than the parent. Only
                // an open child's lowlink can bring the parent further back.
                parent.low = parent.low.min(frame.low);
                parent.properties.inherit(frame.properties);
                frame = parent;
            }
            debug_assert!(active.is_empty());
        }
        drop((frames, active));

        let mut facts = Self::new();
        for (idx, desc) in module.functions.iter().enumerate() {
            let Visit::Done(properties) = state[idx] else {
                continue;
            };
            // Always seal the full checked body, including any skipped tail.
            let bytecode_digest =
                Self::function_bytecode_digest(module, desc.id).expect("checked function body");
            let mut param_reps = List::with_capacity(desc.params.len());
            let mut param_ownership = List::with_capacity(desc.params.len());
            for (p_idx, p) in desc.params.iter().enumerate() {
                let (mut rep, mut own) = classify_type_ref(&p.type_ref);
                if let Some(sem_params) = &desc.semantic_params
                    && let Some(Some(sem_ty)) = sem_params.get(p_idx)
                {
                    let (sem_rep, sem_own) = classify_type_ref(sem_ty);
                    if sem_rep != rep {
                        rep = ValueRep::TaggedValue;
                    }
                    // `semantic_params` preserves `&` / `&mut` / `&checked`
                    // whereas `params[i].type_ref` strips outer references.
                    own = sem_own;
                }
                param_reps.push(rep);
                param_ownership.push(own);
            }
            let (mut return_rep, mut return_ownership) = classify_type_ref(&desc.return_type);
            if let Some(sem_ret) = &desc.semantic_return {
                let (sem_rep, sem_own) = classify_type_ref(sem_ret);
                if sem_rep != return_rep {
                    return_rep = ValueRep::TaggedValue;
                }
                return_ownership = sem_own;
            }
            let _ = facts.insert(FunctionExecutionFact {
                function_id: desc.id,
                param_reps,
                param_ownership,
                return_rep,
                return_ownership,
                pure_no_alloc: properties.pure_no_alloc,
                may_throw: properties.may_throw,
                bytecode_digest,
            });
        }
        facts
    }
}
