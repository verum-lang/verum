//! VBC → MLIR Lowering for GPU Path
//!
//! Converts VBC (Verum Bytecode) instructions to MLIR operations with proper
//! operand wiring. The GPU path handles tensor operations, GPU kernel launches,
//! and scalar pass-through for hybrid CPU+GPU functions.
//!
//! # Architecture
//!
//! ```text
//! VBC Module (GPU functions)
//!  │
//!  ▼
//! ┌─────────────────────────────────────────────────────────────────────┐
//! │ VBC → MLIR LOWERING (this module) │
//! │ │
//! │ VBC tensors → verum.tensor / linalg / arith dialect │
//! │ VBC GPU ops → gpu dialect │
//! │ VBC scalar → arith dialect (hybrid CPU+GPU pass-through) │
//! └─────────────────────────────────────────────────────────────────────┘
//! ```

use crate::binary64::{Integral, Step};
use verum_common::{List, Map, Maybe, Text};

use verum_mlir::{
    Context, Error as MlirError,
    dialect::{arith, func, scf},
    ir::{
        Attribute, Block, BlockLike, Identifier, Location, Module, Region, RegionLike, Type, Value,
        ValueLike,
        attribute::{FloatAttribute, IntegerAttribute, StringAttribute, TypeAttribute},
        operation::{Operation, OperationBuilder, OperationLike, OperationResult},
        r#type::{FunctionType, IntegerType, RankedTensorType},
    },
};

use verum_vbc::{
    instruction::{
        ArithSubOpcode, BinaryFloatOp, BinaryIntOp, BitwiseOp, Instruction, Opcode,
        RETIRED_TENSOR_SUM_SUB_OP, Reg, TENSOR_EXT_ESCAPE_SUB_OP, TensorDType, TensorSubOpcode,
        UnaryFloatOp, UnaryIntOp,
    },
    module::{CallingConvention, VbcModule},
    types::{TypeId, TypeRef},
};

/// Sentinel for dynamic dimensions in `RankedTensorType` (`u64::MAX` = -1 in two's complement).
const DYNAMIC: u64 = u64::MAX;

/// Result type for VBC → MLIR lowering operations.
pub type Result<T> = std::result::Result<T, VbcMlirError>;

fn carrier_name(opcode: Opcode, sub_op: Maybe<u8>) -> Text {
    let family = opcode.mnemonic();
    let Some(code) = sub_op else {
        return format!("{family} missing sub_op").into();
    };
    let mnemonic = match (opcode, code) {
        (Opcode::ArithExtended, _) => ArithSubOpcode::from_byte(code).map(ArithSubOpcode::mnemonic),
        (Opcode::TensorExtended, TENSOR_EXT_ESCAPE_SUB_OP) => Some("escape"),
        (Opcode::TensorExtended, RETIRED_TENSOR_SUM_SUB_OP) => Some("retired"),
        (Opcode::TensorExtended, _) => {
            TensorSubOpcode::from_byte(code).map(TensorSubOpcode::mnemonic)
        }
        _ => None,
    }
    .unwrap_or("unknown");
    format!("{family} sub_op=0x{code:02X} {mnemonic}").into()
}

fn rejected_tensor(sub_op: u8, operands: &[u8]) -> Text {
    let header = carrier_name(Opcode::TensorExtended, Some(sub_op));
    if sub_op != TensorSubOpcode::ReduceFromArgs.to_byte() {
        return header;
    }
    // The mode follows a variable-width destination. Only a decoded layout
    // establishes the mode. The operation itself is a runtime register.
    let args = match verum_vbc::encoding::decode_tensor_reduction_operands(operands, &mut 0) {
        Ok(args) => args,
        Err(error) => return format!("{header}: {error:?}").into(),
    };
    let mode = match args.axis {
        None => "all".into(),
        Some(axis) if args.keep => format!("keepdim(r{})", axis.0),
        Some(axis) => format!("axis(r{})", axis.0),
    };
    format!(
        "{header} mode={mode} dst=r{} storage=r{} operation=r{}",
        args.dst.0, args.storage.0, args.operation.0
    )
    .into()
}

// =============================================================================
// Error Types
// =============================================================================

/// Errors that can occur during VBC → MLIR lowering.
#[derive(Debug, Clone)]
pub enum VbcMlirError {
    /// Unsupported VBC instruction for GPU lowering.
    UnsupportedInstruction { opcode: u8, name: String },
    /// Type conversion failed.
    TypeConversionFailed { vbc_type: String, reason: String },
    /// MLIR operation build failed.
    MlirBuildFailed { op: String, reason: String },
    /// Function not found.
    FunctionNotFound { id: u32 },
    /// Register not found in value map.
    RegisterNotFound { reg: u16 },
    /// GPU target not available.
    GpuTargetNotAvailable { target: String },
    /// Invalid tensor shape.
    InvalidTensorShape { reason: String },
    /// Internal MLIR error.
    InternalMlirError(String),
}

impl std::fmt::Display for VbcMlirError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnsupportedInstruction { opcode, name } => write!(
                f,
                "Unsupported GPU instruction: {} (0x{:02X})",
                name, opcode
            ),
            Self::TypeConversionFailed { vbc_type, reason } => {
                write!(f, "Type conversion failed for {}: {}", vbc_type, reason)
            }
            Self::MlirBuildFailed { op, reason } => {
                write!(f, "MLIR operation {} build failed: {}", op, reason)
            }
            Self::FunctionNotFound { id } => write!(f, "Function not found: {}", id),
            Self::RegisterNotFound { reg } => write!(f, "read of undefined register r{}", reg),
            Self::GpuTargetNotAvailable { target } => {
                write!(f, "GPU target not available: {}", target)
            }
            Self::InvalidTensorShape { reason } => write!(f, "Invalid tensor shape: {}", reason),
            Self::InternalMlirError(msg) => write!(f, "Internal MLIR error: {}", msg),
        }
    }
}

impl std::error::Error for VbcMlirError {}

impl From<MlirError> for VbcMlirError {
    fn from(e: MlirError) -> Self {
        VbcMlirError::InternalMlirError(format!("{:?}", e))
    }
}

// =============================================================================
// GPU Target
// =============================================================================

/// GPU target for code generation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GpuTarget {
    /// NVIDIA CUDA (PTX)
    Cuda,
    /// AMD ROCm (HSACO)
    Rocm,
    /// Vulkan (SPIR-V)
    Vulkan,
    /// Apple Metal
    Metal,
}

/// Per-variant projection for [`GpuTarget`].
///
/// Three parallel `match` blocks (legacy `target_triple` / `dialect`
/// / `memory_space`) folded into per-variant fields. These all gate
/// the GPU-MLIR lowering path — a wrong classification would
/// silently miscompile (e.g. wrong target_triple → wrong PTX/HSACO
/// emission; wrong memory_space → wrong memref attribute).
///
/// `name` is the canonical short identifier accepted by `from_str`
/// / returned by `as_str` (`"cuda"` / `"rocm"` / `"vulkan"` /
/// `"metal"`). `target_triple` is the MLIR-side target triple;
/// `dialect` is the primary MLIR dialect for this target's
/// device-side code; `memory_space` is the memref memory-space
/// identifier (1 for CUDA/ROCm device global memory; 0 for
/// Vulkan/Metal where the host-shared memory model uses the
/// default address space).
#[derive(Debug, Clone, Copy)]
pub struct GpuTargetMeta {
    pub name: &'static str,
    pub target_triple: &'static str,
    pub dialect: &'static str,
    pub memory_space: u64,
}

impl GpuTarget {
    pub const ALL: &'static [Self] = &[Self::Cuda, Self::Rocm, Self::Vulkan, Self::Metal];

    pub const fn meta(self) -> GpuTargetMeta {
        match self {
            Self::Cuda => GpuTargetMeta {
                name: "cuda",
                target_triple: "nvptx64-nvidia-cuda",
                dialect: "nvvm",
                memory_space: 1,
            },
            Self::Rocm => GpuTargetMeta {
                name: "rocm",
                target_triple: "amdgpu-amd-amdhsa",
                dialect: "rocdl",
                memory_space: 1,
            },
            Self::Vulkan => GpuTargetMeta {
                name: "vulkan",
                target_triple: "spirv64-unknown-vulkan",
                dialect: "spirv",
                memory_space: 0,
            },
            Self::Metal => GpuTargetMeta {
                name: "metal",
                target_triple: "air64-apple-macos",
                dialect: "metal",
                memory_space: 0,
            },
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        for v in Self::ALL {
            if v.meta().name == s {
                return Some(*v);
            }
        }
        None
    }

    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().name
    }

    /// Returns the MLIR target triple.
    #[inline]
    pub const fn target_triple(&self) -> &'static str {
        self.meta().target_triple
    }

    /// Returns the primary dialect name.
    #[inline]
    pub const fn dialect(&self) -> &'static str {
        self.meta().dialect
    }

    /// Returns the GPU memory space identifier for memrefs.
    #[inline]
    pub const fn memory_space(&self) -> u64 {
        self.meta().memory_space
    }
}

// =============================================================================
// Configuration & Statistics
// =============================================================================

/// Configuration for VBC → MLIR lowering.
#[derive(Debug, Clone)]
pub struct GpuLoweringConfig {
    /// Target GPU platform.
    pub target: GpuTarget,
    /// Optimization level (0-3).
    pub opt_level: u8,
    /// Enable tensor core operations (NVIDIA).
    pub enable_tensor_cores: bool,
    /// Maximum shared memory per block (bytes).
    pub max_shared_memory: usize,
    /// Default block size for kernel launches.
    pub default_block_size: [u32; 3],
    /// Enable async memory operations.
    pub enable_async_copy: bool,
    /// Enable debug info in generated code.
    pub debug_info: bool,
}

impl Default for GpuLoweringConfig {
    fn default() -> Self {
        Self {
            target: GpuTarget::Cuda,
            opt_level: 2,
            enable_tensor_cores: true,
            max_shared_memory: 48 * 1024,
            default_block_size: [256, 1, 1],
            enable_async_copy: true,
            debug_info: false,
        }
    }
}

impl GpuLoweringConfig {
    /// Use one device policy for VBC lowering and the subsequent GPU passes.
    pub fn for_target(target: GpuTarget) -> Self {
        match target {
            GpuTarget::Cuda => Self::cuda(),
            GpuTarget::Rocm => Self::rocm(),
            GpuTarget::Vulkan => Self::vulkan(),
            GpuTarget::Metal => Self {
                target,
                enable_tensor_cores: false,
                max_shared_memory: 32 * 1024,
                ..Default::default()
            },
        }
    }

    pub fn cuda() -> Self {
        Self::default()
    }
    pub fn rocm() -> Self {
        Self {
            target: GpuTarget::Rocm,
            enable_tensor_cores: false,
            max_shared_memory: 64 * 1024,
            ..Default::default()
        }
    }
    pub fn vulkan() -> Self {
        Self {
            target: GpuTarget::Vulkan,
            enable_tensor_cores: false,
            max_shared_memory: 32 * 1024,
            ..Default::default()
        }
    }
}

/// Statistics collected during GPU lowering.
#[derive(Debug, Clone, Default)]
pub struct GpuLoweringStats {
    pub instructions_processed: usize,
    pub mlir_ops_generated: usize,
    pub tensor_ops: usize,
    pub kernel_launches: usize,
    pub memory_transfers: usize,
    pub functions_lowered: usize,
    pub shared_memory_allocs: usize,
    pub tensor_core_ops: usize,
    /// Unsupported non-GPU instructions encountered before lowering failed.
    pub skipped_cpu_ops: usize,
    /// `Instruction::GpuExtended` occurrences whose sub-opcode has no
    /// MLIR handler yet.  Architectural invariant: every GPU compute
    /// sub-opcode MUST eventually be lowered to a `gpu.*` / `linalg.*`
    /// MLIR op — silent skip used to mask gaps as "CPU-only instruction".
    /// Non-zero readings here indicate Этап C (compute unification) is
    /// incomplete.
    pub unhandled_gpu_extended: usize,
    /// First native trap requiring a device fault protocol (function, VBC byte offset, register).
    pub first_divisor_trap: Maybe<(Text, usize, u16)>,
}

impl GpuLoweringStats {
    pub fn tensor_op_ratio(&self) -> f64 {
        if self.instructions_processed == 0 {
            0.0
        } else {
            self.tensor_ops as f64 / self.instructions_processed as f64
        }
    }
}

// =============================================================================
// Main Lowering
// =============================================================================

/// Main VBC → MLIR lowering for the GPU path.
pub struct VbcToMlirGpuLowering<'ctx> {
    context: &'ctx Context,
    config: GpuLoweringConfig,
    stats: GpuLoweringStats,
}

/// Host wrappers must never become device exports as a side effect of enabling JIT.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ExportAbi {
    Native,
    PackedHost,
}

/// SSA values are owned by the current function's entry block, not its context.
/// Drop the register bindings before transferring the block to its region.
struct FunctionValues<'ctx, 'block> {
    block: &'block Block<'ctx>,
    abi: ExportAbi,
    registers: Map<u16, Value<'ctx, 'block>>,
    register_count: u16,
    result_type: Maybe<Type<'ctx>>,
}

impl<'ctx, 'block> FunctionValues<'ctx, 'block> {
    fn check_register(&self, reg: Reg) -> Result<()> {
        if reg.0 >= self.register_count {
            return Err(VbcMlirError::MlirBuildFailed {
                op: format!("register r{}", reg.0),
                reason: format!("outside register frame of size {}", self.register_count),
            });
        }
        Ok(())
    }

    fn get(&self, reg: Reg) -> Result<Value<'ctx, 'block>> {
        self.check_register(reg)?;
        self.registers
            .get(&reg.0)
            .copied()
            .ok_or(VbcMlirError::RegisterNotFound { reg: reg.0 })
    }

    fn set(&mut self, dst: Reg, value: Value<'ctx, 'block>) -> Result<()> {
        self.check_register(dst)?;
        self.registers.insert(dst.0, value);
        Ok(())
    }
}

impl<'ctx> VbcToMlirGpuLowering<'ctx> {
    pub fn new(context: &'ctx Context, config: GpuLoweringConfig) -> Self {
        // Surface 4 inert GpuLoweringConfig fields via tracing —
        // same misleading-knob pattern as the AotConfig wiring in
        // 07213987. Pre-fix `opt_level`, `max_shared_memory`,
        // `default_block_size`, and `enable_async_copy` were set in
        // Default + cuda()/rocm()/vulkan() presets but no production
        // path consumed them: a manifest declaring `[gpu] opt_level = 0`
        // (or any non-default value of these four) silently fell
        // through to the hardcoded MLIR pass behaviour.
        //

        // Emit at construction time, gated on any non-default value
        // so the default path stays log-quiet. Operators see the gap
        // ("manifest knob set, codegen ignored it") in logs rather
        // than silently believing their setting was honoured.
        let defaults = GpuLoweringConfig::default();
        if config.opt_level != defaults.opt_level
            || config.max_shared_memory != defaults.max_shared_memory
            || config.default_block_size != defaults.default_block_size
            || config.enable_async_copy != defaults.enable_async_copy
        {
            tracing::debug!(
                target: "verum_codegen::mlir::gpu_lowering",
                opt_level = config.opt_level,
                max_shared_memory = config.max_shared_memory,
                default_block_size = ?config.default_block_size,
                enable_async_copy = config.enable_async_copy,
                "GpuLoweringConfig: non-default knobs set but not consumed by the \
                 current MLIR lowering — these flags reach codegen as data only. \
                 Pass-pipeline + kernel-launch behaviour comes from the GPU pass \
                 manager (mlir/passes/gpu_pipeline.rs); thread these knobs through \
                 there to make them load-bearing."
            );
        }
        Self {
            context,
            config,
            stats: GpuLoweringStats::default(),
        }
    }

    pub fn config(&self) -> &GpuLoweringConfig {
        &self.config
    }
    pub fn stats(&self) -> &GpuLoweringStats {
        &self.stats
    }

    // =========================================================================
    // Type helpers
    // =========================================================================

    fn i64_type(&self) -> Type<'ctx> {
        IntegerType::new(self.context, 64).into()
    }
    fn f64_type(&self) -> Type<'ctx> {
        Type::float64(self.context)
    }
    fn index_type(&self) -> Type<'ctx> {
        Type::index(self.context)
    }

    #[allow(dead_code)] // parked, T0179 GPU epic
    fn dynamic_nd_tensor(&self, ndims: usize, elem: Type<'ctx>) -> Type<'ctx> {
        let shape = vec![DYNAMIC; ndims];
        RankedTensorType::new(&shape, elem, None).into()
    }

    #[allow(dead_code)] // parked, T0179 GPU epic
    fn tensor_dtype_to_mlir(&self, dtype: TensorDType) -> Type<'ctx> {
        match dtype {
            TensorDType::F64 => Type::float64(self.context),
            TensorDType::F32 => Type::float32(self.context),
            TensorDType::F16 => Type::float16(self.context),
            TensorDType::BF16 => Type::bfloat16(self.context),
            TensorDType::I64 | TensorDType::U64 => IntegerType::new(self.context, 64).into(),
            TensorDType::I32 | TensorDType::U32 => IntegerType::new(self.context, 32).into(),
            TensorDType::I16 | TensorDType::U16 => IntegerType::new(self.context, 16).into(),
            TensorDType::I8 | TensorDType::U8 => IntegerType::new(self.context, 8).into(),
            TensorDType::Bool => IntegerType::new(self.context, 1).into(),
            TensorDType::Complex64 => Type::float32(self.context),
            TensorDType::Complex128 => Type::float64(self.context),
        }
    }

    // =========================================================================
    // Value map helpers
    // =========================================================================

    fn get_index_value<'block>(
        &self,
        values: &FunctionValues<'ctx, 'block>,
        reg: Reg,
        location: Location<'ctx>,
    ) -> Result<Value<'ctx, 'block>> {
        let val = values.get(reg)?;
        if val.r#type() != self.i64_type() {
            return Err(VbcMlirError::TypeConversionFailed {
                vbc_type: format!("r{} ({})", reg.0, val.r#type()),
                reason: "a GPU index requires an Int".into(),
            });
        }
        let cast_op = values.block.append_operation(
            OperationBuilder::new("arith.index_cast", location)
                .add_operands(&[val])
                .add_results(&[self.index_type()])
                .build()?,
        );
        Ok(cast_op.result(0)?.into())
    }

    // =========================================================================
    // Operation builder helpers
    // =========================================================================

    fn build_and_store(
        &self,
        values: &mut FunctionValues<'ctx, '_>,
        dst: Reg,
        op_name: &str,
        operands: &[Value<'ctx, '_>],
        result_types: &[Type<'ctx>],
        location: Location<'ctx>,
    ) -> Result<()> {
        let op = OperationBuilder::new(op_name, location)
            .add_operands(operands)
            .add_results(result_types)
            .build()
            .map_err(|e| VbcMlirError::MlirBuildFailed {
                op: op_name.into(),
                reason: format!("{:?}", e),
            })?;
        let attached = values.block.append_operation(op);
        let result = attached
            .result(0)
            .map_err(|_| VbcMlirError::MlirBuildFailed {
                op: op_name.into(),
                reason: "no result".into(),
            })?;
        values.set(dst, result.into())?;
        Ok(())
    }

    fn build_void(
        &self,
        block: &Block<'ctx>,
        op_name: &str,
        operands: &[Value<'ctx, '_>],
        location: Location<'ctx>,
    ) -> Result<()> {
        let op = OperationBuilder::new(op_name, location)
            .add_operands(operands)
            .build()
            .map_err(|e| VbcMlirError::MlirBuildFailed {
                op: op_name.into(),
                reason: format!("{:?}", e),
            })?;
        block.append_operation(op);
        Ok(())
    }

    // =========================================================================
    // Module & Function Lowering
    // =========================================================================

    pub fn lower_module(&mut self, vbc_module: &VbcModule) -> Result<Module<'ctx>> {
        self.lower_module_with_abi(vbc_module, ExportAbi::Native)
    }

    pub(super) fn lower_module_with_abi(
        &mut self,
        vbc_module: &VbcModule,
        abi: ExportAbi,
    ) -> Result<Module<'ctx>> {
        let location = Location::unknown(self.context);
        self.stats = GpuLoweringStats::default();
        let module = Module::new(location);
        // Architectural invariant (Этап Б target-aware routing):
        // the MLIR GPU pipeline owns ONLY the GPU compute partition —
        // functions tagged `is_gpu_only = true` (i.e. carrying
        // `@device(gpu)`).  The CPU host code is owned by the LLVM
        // pipeline.  Filtering here closes the dual-lowering hole:
        // a function with no `@device(gpu)` annotation never reaches
        // the GPU path, even when the module overall has GPU kernels
        // present.
        for (func_id, func_desc) in vbc_module.functions.iter().enumerate() {
            if !func_desc.is_gpu_only {
                continue;
            }
            let func_op = self.lower_function(func_id as u32, func_desc, vbc_module, abi)?;
            module.body().append_operation(func_op);
            self.stats.functions_lowered += 1;
        }
        Ok(module)
    }

    fn lower_function(
        &mut self,
        func_id: u32,
        func_desc: &verum_vbc::module::FunctionDescriptor,
        module: &VbcModule,
        abi: ExportAbi,
    ) -> Result<Operation<'ctx>> {
        let location = Location::unknown(self.context);
        let symbol = module.strings.get(func_desc.name);
        let name = symbol.unwrap_or("unknown");
        let bytecode_offset = func_desc.bytecode_offset as usize;
        let bytecode_len = func_desc.bytecode_length as usize;
        let bytecode = module.bytecode.get(bytecode_offset..)
            .and_then(|tail| tail.get(..bytecode_len))
            .filter(|bytes| !bytes.is_empty())
            .ok_or_else(|| VbcMlirError::MlirBuildFailed {
                op: format!("GPU function '{name}' (id {func_id})"),
                reason: format!("invalid bytecode range: offset {bytecode_offset}, length {bytecode_len}, module size {}", module.bytecode.len()),
            })?;

        // VBC arguments occupy the first registers in declaration order.
        // Only plain scalar ABI slots are representable by this lowering.
        let invalid = |reason| VbcMlirError::MlirBuildFailed {
            op: format!("GPU function '{name}' (id {func_id})"),
            reason,
        };
        // LLVM creates _mlir_ciface_NAME and ExecutionEngine creates _mlir_*
        // wrappers. Never let a VBC declaration impersonate either namespace.
        if abi == ExportAbi::PackedHost
            && (symbol.is_none()
                || name.is_empty()
                || name.chars().any(char::is_control)
                || name.starts_with("_mlir_")
                || name.starts_with("llvm."))
        {
            return Err(invalid("invalid or reserved JIT export name".into()));
        }
        // Native code can introduce llvm.trap even when no such call is
        // present in the VBC. Never link a user definition into this namespace.
        if name.starts_with("llvm.") {
            return Err(invalid("reserved LLVM intrinsic name".into()));
        }
        if func_desc.closure_capture_count.is_some()
            || !func_desc.contexts.is_empty()
            || func_desc.is_generator
            || func_desc.calling_convention != CallingConvention::C
            || func_desc
                .source_signature
                .as_ref()
                .is_some_and(|sig| sig.is_variadic || sig.is_async)
        {
            return Err(invalid(
                "unsupported GPU calling convention or hidden arguments".into(),
            ));
        }
        if func_desc.params.len() > usize::from(func_desc.register_count) {
            return Err(invalid(format!(
                "{} parameters exceed register frame of size {}",
                func_desc.params.len(),
                func_desc.register_count
            )));
        }
        let scalar = |ty: &TypeRef| match ty {
            TypeRef::Concrete(TypeId::INT) => Some(self.i64_type()),
            TypeRef::Concrete(TypeId::FLOAT) => Some(self.f64_type()),
            _ => None,
        };
        // A scalar ABI slot cannot erase a declared aggregate or reference.
        // Synthetic VBC may carry only ABI types. When a declaration exists,
        // require complete evidence and follow the module's actual aliases.
        let declared_params = func_desc.semantic_parameter_types();
        if declared_params.is_none()
            && (func_desc.semantic_params.is_some()
                || (func_desc.source_signature.is_some() && !func_desc.params.is_empty()))
        {
            return Err(invalid("incomplete GPU parameter declarations".into()));
        }
        let matches_slot = |declared: &TypeRef, slot: &TypeRef| {
            verum_vbc::type_identity::canonical_type(module, declared)
                .is_ok_and(|canonical| &canonical == slot)
        };
        let mut inputs = List::with_capacity(func_desc.params.len());
        let mut arguments = List::with_capacity(func_desc.params.len());
        for (slot, param) in func_desc.params.iter().enumerate() {
            let ty = scalar(&param.type_ref).ok_or_else(|| {
                invalid(format!(
                    "unsupported parameter type at r{slot}, expected Int or Float"
                ))
            })?;
            if let Some(declared) = declared_params
                && !declared[slot]
                    .as_ref()
                    .is_some_and(|ty| matches_slot(ty, &param.type_ref))
            {
                return Err(invalid(format!(
                    "unsupported parameter type at r{slot}, declaration does not establish the scalar ABI"
                )));
            }
            inputs.push(ty);
            arguments.push((ty, location));
        }
        let result_type = match &func_desc.return_type {
            TypeRef::Concrete(TypeId::UNIT) => None,
            ty => Some(scalar(ty).ok_or_else(|| {
                invalid("unsupported return type, expected Unit, Int or Float".into())
            })?),
        };
        let result_matches = match &func_desc.semantic_return {
            Some(ty) => matches_slot(ty, &func_desc.return_type),
            None => func_desc
                .source_signature
                .as_ref()
                .is_none_or(|signature| signature.return_type.is_none()),
        };
        if !result_matches {
            return Err(invalid(
                "unsupported return type, declaration does not establish the scalar ABI".into(),
            ));
        }
        let func_type = FunctionType::new(self.context, inputs.as_slice(), result_type.as_slice());
        let entry_block = Block::new(arguments.as_slice());

        let mut values = FunctionValues {
            block: &entry_block,
            abi,
            registers: Map::new(),
            register_count: func_desc.register_count,
            result_type,
        };
        for slot in 0..inputs.len() {
            // Bounded by the checked u16 register_count.
            values.set(Reg(slot as u16), entry_block.argument(slot)?.into())?;
        }
        let mut offset = 0;
        let mut returned = false;
        while offset < bytecode.len() {
            let start_offset = offset;
            let opcode = bytecode[start_offset];
            let carrier = match opcode {
                b if b == Opcode::ArithExtended.to_byte() => Some(Opcode::ArithExtended),
                b if b == Opcode::TensorExtended.to_byte() => Some(Opcode::TensorExtended),
                _ => None,
            };
            let site = || {
                let unit = if carrier.is_some() {
                    " (byte offset)"
                } else {
                    ""
                };
                format!("GPU function '{name}' at pc {start_offset}{unit}")
            };
            let instr =
                verum_vbc::bytecode::decode_instruction(bytecode, &mut offset).map_err(|e| {
                    // A damaged envelope can still have a complete header.
                    // Read only within this function, never into its neighbour.
                    let name = if let Some(kind) = carrier {
                        let header = carrier_name(kind, bytecode.get(start_offset + 1).copied());
                        format!("decode error in {} for {header}: {e:?}", site())
                    } else {
                        format!("decode error in {}: {e:?}", site())
                    };
                    VbcMlirError::UnsupportedInstruction { opcode, name }
                })?;
            self.lower_instruction(&mut values, &instr, opcode, location, (name, start_offset))
                .map_err(|error| VbcMlirError::MlirBuildFailed {
                    op: site(),
                    reason: error.to_string(),
                })?;
            self.stats.instructions_processed += 1;
            returned = matches!(instr, Instruction::Ret { .. } | Instruction::RetV);
            if returned && offset != bytecode.len() {
                return Err(invalid(format!(
                    "unexpected bytecode after return at pc {start_offset}"
                )));
            }
        }

        drop(values);
        // A terminator in the generated IR is no substitute for an explicit
        // return in the bytecode, even for a Unit function.
        if !returned {
            return Err(invalid(format!(
                "missing return at end of bytecode (pc {offset})"
            )));
        }

        let region = Region::new();
        region.append_block(entry_block);
        let interface = (abi == ExportAbi::PackedHost).then(|| {
            (
                Identifier::new(self.context, "llvm.emit_c_interface"),
                Attribute::unit(self.context),
            )
        });
        let func_op = func::func(
            self.context,
            StringAttribute::new(self.context, name),
            TypeAttribute::new(func_type.into()),
            region,
            interface.as_slice(),
            location,
        );
        Ok(func_op)
    }

    // =========================================================================
    // Instruction Dispatch
    // =========================================================================

    fn float_unary(
        &self,
        values: &mut FunctionValues<'ctx, '_>,
        dst: Reg,
        src: Reg,
        name: &str,
        location: Location<'ctx>,
    ) -> Result<()> {
        let arg = values.get(src)?;
        if arg.r#type() != self.f64_type() {
            return Err(VbcMlirError::TypeConversionFailed {
                vbc_type: format!("r{} ({})", src.0, arg.r#type()),
                reason: format!("{name} requires a Float"),
            });
        }
        // No fast-math flags or comparisons. Negation flips the sign of
        // zero and absolute value must also clear the sign bit of a NaN.
        self.build_and_store(values, dst, name, &[arg], &[self.f64_type()], location)
    }

    // Use integer SSA even when the host can lower a rounding intrinsic:
    // this module can be translated for a different machine. A libm call
    // materialized by a backend would not be a portable scalar operation.
    fn float_integral<'block>(
        &mut self,
        values: &mut FunctionValues<'ctx, 'block>,
        dst: Reg,
        src: Reg,
        mode: Integral,
        location: Location<'ctx>,
    ) -> Result<()> {
        use arith::CmpiPredicate as P;
        let input = values.get(src)?;
        values.check_register(dst)?;
        if input.r#type() != self.f64_type() {
            return Err(VbcMlirError::TypeConversionFailed {
                vbc_type: format!("r{} ({})", src.0, input.r#type()),
                reason: "integral rounding requires a Float".into(),
            });
        }
        let block = values.block;
        let context = self.context;
        let int = self.i64_type();
        let mut append = |op: Operation<'ctx>| -> Result<Value<'ctx, 'block>> {
            let value = block.append_operation(op).result(0)?.into();
            self.stats.mlir_ops_generated += 1;
            Ok(value)
        };
        let raw = append(arith::bitcast(input, int, location))?;
        let bits = mode.lower(raw, |step, _| {
            use Step::*;
            append(match step {
                Const(n) => arith::constant(
                    context,
                    IntegerAttribute::new(int, n as i64).into(),
                    location,
                ),
                And(a, b) => arith::andi(a, b, location),
                Or(a, b) => arith::ori(a, b, location),
                Xor(a, b) => arith::xori(a, b, location),
                Shl(a, b) => arith::shli(a, b, location),
                Shr(a, b) => arith::shrui(a, b, location),
                Add(a, b) => arith::addi(a, b, location),
                Sub(a, b) => arith::subi(a, b, location),
                Eq(a, b) => arith::cmpi(context, P::Eq, a, b, location),
                Ne(a, b) => arith::cmpi(context, P::Ne, a, b, location),
                Ult(a, b) => arith::cmpi(context, P::Ult, a, b, location),
                Uge(a, b) => arith::cmpi(context, P::Uge, a, b, location),
                Select(cond, yes, no) => arith::select(cond, yes, no, location),
            })
        })?;
        // As with a single-operation lowering, dispatch counts the final op.
        let last = block.append_operation(arith::bitcast(bits, self.f64_type(), location));
        values.set(dst, last.result(0)?.into())
    }

    // Keep the overflow pair away from both divsi and remsi. With the
    // original MIN dividend, +1 gives exactly the two wrapping results.
    // Zero handling is a separate fault contract. Unsigned ops never use this guard.
    fn wrapping_signed_divisor<'block>(
        &mut self,
        block: &'block Block<'ctx>,
        [lhs, rhs]: [Value<'ctx, 'block>; 2],
        location: Location<'ctx>,
    ) -> Result<Value<'ctx, 'block>> {
        let context = self.context;
        let int = self.i64_type();
        let mut append = |op: Operation<'ctx>| -> Result<Value<'ctx, 'block>> {
            let value = block.append_operation(op).result(0)?.into();
            self.stats.mlir_ops_generated += 1;
            Ok(value)
        };
        let constant = |n| arith::constant(context, IntegerAttribute::new(int, n).into(), location);
        let min = append(constant(i64::MIN))?;
        let neg_one = append(constant(-1))?;
        let one = append(constant(1))?;
        let eq = |a, b| arith::cmpi(context, arith::CmpiPredicate::Eq, a, b, location);
        let at_min = append(eq(lhs, min))?;
        let by_neg_one = append(eq(rhs, neg_one))?;
        let overflow = append(arith::andi(at_min, by_neg_one, location))?;
        append(arith::select(overflow, one, rhs, location))
    }

    // Read the actual SSA definition, including aliases via Mov. A previous
    // constant in the same physical register proves nothing about this use.
    fn checked_divisor<'block>(
        &mut self,
        values: &FunctionValues<'ctx, 'block>,
        reg: Reg,
        divisor: Value<'ctx, 'block>,
        location: Location<'ctx>,
        (name, pc): (&str, usize),
    ) -> Result<Value<'ctx, 'block>> {
        let known = OperationResult::try_from(divisor).ok().and_then(|result| {
            let op = result.owner();
            if op.name() != Identifier::new(self.context, "arith.constant") {
                return None;
            }
            Some(
                IntegerAttribute::try_from(op.attribute("value").ok()?)
                    .ok()?
                    .value(),
            )
        });
        let reject = |reason: &str| VbcMlirError::MlirBuildFailed {
            op: format!("integer division or remainder (divisor r{})", reg.0),
            reason: reason.into(),
        };
        match known {
            Some(0) => return Err(reject("zero integer divisor")),
            Some(_) => return Ok(divisor),
            // An in-process JIT cannot deliver a trap to its caller.
            None if values.abi == ExportAbi::PackedHost => {
                return Err(reject(
                    "packed host JIT requires a proven nonzero integer divisor",
                ));
            }
            None => {}
        }

        // Native AOT fails even when the quotient is dead. Keep both the
        // observable fault and a total arithmetic operand so that moving
        // or folding a division cannot introduce division by zero.
        let block = values.block;
        let constant = |n| {
            arith::constant(
                self.context,
                IntegerAttribute::new(self.i64_type(), n).into(),
                location,
            )
        };
        let zero = block.append_operation(constant(0)).result(0)?.into();
        let one = block.append_operation(constant(1)).result(0)?.into();
        let is_zero = block
            .append_operation(arith::cmpi(
                self.context,
                arith::CmpiPredicate::Eq,
                divisor,
                zero,
                location,
            ))
            .result(0)?
            .into();
        let fault = Region::new();
        let body = Block::new(&[]);
        body.append_operation(OperationBuilder::new("llvm.intr.trap", location).build()?);
        body.append_operation(scf::r#yield(&[], location));
        fault.append_block(body);
        block.append_operation(scf::r#if(is_zero, &[], fault, Region::new(), location));
        let safe = block.append_operation(arith::select(is_zero, one, divisor, location));
        self.stats.mlir_ops_generated += 7;
        self.stats
            .first_divisor_trap
            .get_or_insert_with(|| (name.into(), pc, reg.0));
        Ok(safe.result(0)?.into())
    }

    fn lower_instruction(
        &mut self,
        values: &mut FunctionValues<'ctx, '_>,
        instr: &Instruction,
        opcode: u8,
        location: Location<'ctx>,
        site: (&str, usize),
    ) -> Result<()> {
        let block = values.block;
        match instr {
            Instruction::Nop => return Ok(()),

            // GPU Operations
            Instruction::GpuLaunch {
                kernel_id,
                grid,
                block: blk,
                shared_mem: _,
                stream: _,
                args,
            } => {
                let mut operands = List::with_capacity(6 + args.len());
                for r in grid {
                    operands.push(self.get_index_value(values, *r, location)?);
                }
                for r in blk {
                    operands.push(self.get_index_value(values, *r, location)?);
                }
                for r in args {
                    operands.push(values.get(*r)?);
                }
                let kernel_name = format!("kernel_{}", kernel_id);
                let mlir_op = OperationBuilder::new("gpu.launch_func", location)
                    .add_operands(operands.as_slice())
                    .add_attributes(&[(
                        verum_mlir::ir::Identifier::new(self.context, "kernel"),
                        StringAttribute::new(self.context, &kernel_name).into(),
                    )])
                    .build()
                    .map_err(|e| VbcMlirError::MlirBuildFailed {
                        op: "gpu.launch_func".into(),
                        reason: format!("{:?}", e),
                    })?;
                block.append_operation(mlir_op);
                self.stats.kernel_launches += 1;
            }

            Instruction::GpuSync { stream } => {
                let ty = values.get(*stream)?.r#type();
                return Err(VbcMlirError::TypeConversionFailed {
                    vbc_type: format!("GpuSync r{} ({ty})", stream.0),
                    reason: "a stream handle cannot serve as a gpu.wait async token".into(),
                });
            }

            // This partition currently admits only scalar parameters. A
            // backend's memory-space number is not evidence that an operand
            // designates a live buffer, or that the two extents agree.
            Instruction::GpuMemcpy {
                dst,
                src,
                direction,
            } => {
                let (route, from, to) = match *direction {
                    0 => ("H2D", "host", "device"),
                    1 => ("D2H", "device", "host"),
                    2 => ("D2D", "device", "device"),
                    _ => {
                        return Err(VbcMlirError::UnsupportedInstruction {
                            opcode,
                            name: format!("GpuMemcpy invalid direction {direction}"),
                        });
                    }
                };
                let d = values.get(*dst)?;
                let s = values.get(*src)?;
                return Err(VbcMlirError::TypeConversionFailed {
                    vbc_type: format!("GpuMemcpy {route}"),
                    reason: format!(
                        "requires {from} source r{} ({}) and {to} destination r{} ({}) with matching typed buffer extents",
                        src.0,
                        s.r#type(),
                        dst.0,
                        d.r#type()
                    ),
                });
            }

            Instruction::GpuAlloc { dst, size, device } => {
                values.check_register(*dst)?;
                for (reg, role) in [(*size, "byte count"), (*device, "device ID")] {
                    let ty = values.get(reg)?.r#type();
                    if ty != self.i64_type() {
                        return Err(VbcMlirError::TypeConversionFailed {
                            vbc_type: format!("GpuAlloc r{} ({ty})", reg.0),
                            reason: format!("{role} requires an Int"),
                        });
                    }
                }
                // gpu.alloc has no device operand. gpu.set_default_device
                // would change other allocations too, even for device zero.
                // The byte count does not describe a 2D tensor of doubles.
                return Err(VbcMlirError::UnsupportedInstruction {
                    opcode,
                    name: format!(
                        "GpuAlloc on {}: no per-allocation device selection for device r{}, byte count r{}",
                        self.config.target.as_str(),
                        device.0,
                        size.0
                    ),
                });
            }

            // GPU Streams/Events
            Instruction::GpuStreamCreate { dst } => {
                self.build_and_store(
                    values,
                    *dst,
                    "gpu.create_stream",
                    &[],
                    &[self.i64_type()],
                    location,
                )?;
            }
            Instruction::GpuStreamWaitEvent { stream, event } => {
                let s = values.get(*stream)?;
                let e = values.get(*event)?;
                self.build_void(block, "gpu.wait", &[s, e], location)?;
            }
            Instruction::GpuEventCreate { dst } => {
                self.build_and_store(
                    values,
                    *dst,
                    "gpu.create_event",
                    &[],
                    &[self.i64_type()],
                    location,
                )?;
            }
            Instruction::GpuEventSynchronize { event } => {
                let e = values.get(*event)?;
                self.build_void(block, "gpu.wait", &[e], location)?;
            }

            Instruction::TensorFlashAttention {
                dst,
                q,
                k,
                v,
                mask,
                scale,
                causal,
            } => {
                values.check_register(*dst)?;
                let query = values.get(*q)?;
                let key = values.get(*k)?;
                let value = values.get(*v)?;
                let mask = match mask {
                    Some(reg) => format!("r{} ({})", reg.0, values.get(*reg)?.r#type()),
                    None => "none".into(),
                };
                let scale_type = values.get(*scale)?.r#type();
                if scale_type != self.f64_type() {
                    return Err(VbcMlirError::TypeConversionFailed {
                        vbc_type: format!("TensorFlashAttention r{} ({scale_type})", scale.0),
                        reason: "scale requires a Float".into(),
                    });
                }
                // No typed tensor producer or consumer of a causal attribute
                // exists here. Never publish an opaque custom op with an
                // invented result rank and an unobservable masking policy.
                return Err(VbcMlirError::TypeConversionFailed {
                    vbc_type: format!("TensorFlashAttention causal={causal}, mask={mask}"),
                    reason: format!(
                        "requires shape-checked tensors for q=r{} ({}), k=r{} ({}), v=r{} ({}) and any supplied mask",
                        q.0,
                        query.r#type(),
                        k.0,
                        key.r#type(),
                        v.0,
                        value.r#type()
                    ),
                });
            }

            // Scalar pass-through (hybrid CPU+GPU)
            Instruction::LoadSmallI { dst, value } => {
                let op = block.append_operation(arith::constant(
                    self.context,
                    IntegerAttribute::new(self.i64_type(), *value as i64).into(),
                    location,
                ));
                values.set(*dst, op.result(0).unwrap().into())?;
            }
            Instruction::LoadI { dst, value } => {
                let op = block.append_operation(arith::constant(
                    self.context,
                    IntegerAttribute::new(self.i64_type(), *value).into(),
                    location,
                ));
                values.set(*dst, op.result(0).unwrap().into())?;
            }
            Instruction::LoadF { dst, value } => {
                let op = block.append_operation(arith::constant(
                    self.context,
                    FloatAttribute::new(self.context, self.f64_type(), *value).into(),
                    location,
                ));
                values.set(*dst, op.result(0).unwrap().into())?;
            }
            Instruction::Mov { dst, src } => {
                let val = values.get(*src)?;
                return values.set(*dst, val);
            }
            Instruction::UnaryI { op, dst, src } => {
                let arg = values.get(*src)?;
                values.check_register(*dst)?;
                if arg.r#type() == self.i64_type() {
                    // No nsw/nuw. Like the VBC interpreter, abs(MIN) must
                    // return MIN, so max(x, wrapping_neg(x)) is well defined.
                    let step = matches!(op, UnaryIntOp::Inc | UnaryIntOp::Dec);
                    let constant = block.append_operation(arith::constant(
                        self.context,
                        IntegerAttribute::new(self.i64_type(), i64::from(step)).into(),
                        location,
                    ));
                    let unit = constant.result(0)?.into();
                    let op = match op {
                        UnaryIntOp::Inc => arith::addi(arg, unit, location),
                        UnaryIntOp::Dec => arith::subi(arg, unit, location),
                        UnaryIntOp::Neg => arith::subi(unit, arg, location),
                        UnaryIntOp::Abs => {
                            let neg = block.append_operation(arith::subi(unit, arg, location));
                            self.stats.mlir_ops_generated += 1;
                            arith::maxsi(arg, neg.result(0)?.into(), location)
                        }
                    };
                    self.stats.mlir_ops_generated += 1;
                    let result = block.append_operation(op);
                    values.set(*dst, result.result(0)?.into())?;
                } else {
                    // Generic NegI/AbsI can carry a Float after specialization.
                    // The SSA operand type, not the destination slot, decides.
                    let name = match op {
                        UnaryIntOp::Neg => "arith.negf",
                        UnaryIntOp::Abs => "math.absf",
                        _ => {
                            return Err(VbcMlirError::TypeConversionFailed {
                                vbc_type: format!("r{} ({})", src.0, arg.r#type()),
                                reason: format!("{op:?} requires an Int"),
                            });
                        }
                    };
                    self.float_unary(values, *dst, *src, name, location)?;
                }
            }
            Instruction::UnaryF {
                op: op @ (UnaryFloatOp::Neg | UnaryFloatOp::Abs),
                dst,
                src,
            } => {
                let name = if *op == UnaryFloatOp::Neg {
                    "arith.negf"
                } else {
                    "math.absf"
                };
                self.float_unary(values, *dst, *src, name, location)?;
            }
            Instruction::UnaryF { op, dst, src } => {
                let Some(mode) = Integral::for_op(*op) else {
                    self.stats.skipped_cpu_ops += 1;
                    return Err(VbcMlirError::UnsupportedInstruction {
                        opcode,
                        name: format!("UnaryF {op:?}"),
                    });
                };
                self.float_integral(values, *dst, *src, mode, location)?;
            }
            Instruction::Bitwise { op, dst, a, b } => {
                use BitwiseOp as Bit;
                // Read the old SSA bindings before a destination alias is rebound.
                // BNot reserves an encoding slot for b but never consumes it.
                let int = |reg: Reg| {
                    let value = values.get(reg)?;
                    if value.r#type() != self.i64_type() {
                        return Err(VbcMlirError::TypeConversionFailed {
                            vbc_type: format!("r{} ({})", reg.0, value.r#type()),
                            reason: format!("{op:?} requires an Int"),
                        });
                    }
                    Ok(value)
                };
                values.check_register(*dst)?;
                let lhs = int(*a)?;
                let constant = |n| {
                    block.append_operation(arith::constant(
                        self.context,
                        IntegerAttribute::new(self.i64_type(), n).into(),
                        location,
                    ))
                };
                let operation = match op {
                    Bit::And => arith::andi(lhs, int(*b)?, location),
                    Bit::Or => arith::ori(lhs, int(*b)?, location),
                    Bit::Xor => arith::xori(lhs, int(*b)?, location),
                    Bit::Not => {
                        let ones = constant(-1).result(0)?.into();
                        self.stats.mlir_ops_generated += 1;
                        arith::xori(lhs, ones, location)
                    }
                    Bit::Shl | Bit::Shr | Bit::Ushr => {
                        // VBC wraps signed counts modulo the word width. Out-of-range
                        // counts must never reach a native shift (LLVM poison).
                        let rhs = int(*b)?;
                        let mask = constant(63).result(0)?.into();
                        let count = block.append_operation(arith::andi(rhs, mask, location));
                        self.stats.mlir_ops_generated += 2;
                        let count = count.result(0)?.into();
                        match op {
                            Bit::Shl => arith::shli(lhs, count, location),
                            Bit::Shr => arith::shrsi(lhs, count, location),
                            Bit::Ushr => arith::shrui(lhs, count, location),
                            _ => unreachable!(),
                        }
                    }
                };
                let result = block.append_operation(operation);
                values.set(*dst, result.result(0)?.into())?;
            }
            Instruction::BinaryI { dst, a, b, .. } | Instruction::BinaryF { dst, a, b, .. } => {
                use BinaryFloatOp as F;
                use BinaryIntOp as I;
                use Instruction::{BinaryF, BinaryI};
                // Generic arithmetic can use BinaryI after Float specialization.
                // Resolve the current SSA operands before rebinding either slot.
                let mut operands = [values.get(*a)?, values.get(*b)?];
                values.check_register(*dst)?;
                let ty = operands[0].r#type();
                let rhs = operands[1].r#type();
                let invalid = |reason: &str| VbcMlirError::TypeConversionFailed {
                    vbc_type: format!("{instr:?}: r{} ({ty}), r{} ({rhs})", a.0, b.0),
                    reason: reason.into(),
                };
                if ty != rhs {
                    return Err(invalid("binary operands require matching scalar types"));
                }
                let name = if ty == self.f64_type() {
                    match instr {
                        BinaryF { op: F::Add, .. } | BinaryI { op: I::Add, .. } => "arith.addf",
                        BinaryF { op: F::Sub, .. } | BinaryI { op: I::Sub, .. } => "arith.subf",
                        BinaryF { op: F::Mul, .. } | BinaryI { op: I::Mul, .. } => "arith.mulf",
                        BinaryF { op: F::Div, .. } => "arith.divf",
                        BinaryF { op: F::Pow, .. } => "math.powf",
                        BinaryF { op: F::Mod, .. } => "arith.remf",
                        // DivI/ModI guard zero in the interpreter, unlike DivF/ModF.
                        // Do not introduce a potential libm call for erased PowI.
                        _ => return Err(invalid("unsupported BinaryI operation on Float")),
                    }
                } else if let BinaryI { op, .. } = instr {
                    if ty != self.i64_type() {
                        return Err(invalid("BinaryI requires two Int or two Float operands"));
                    }
                    if matches!(op, I::Div | I::Mod | I::UDiv | I::UMod) {
                        operands[1] =
                            self.checked_divisor(values, *b, operands[1], location, site)?;
                    }
                    if matches!(op, I::Div | I::Mod) {
                        operands[1] = self.wrapping_signed_divisor(block, operands, location)?;
                    }
                    match op {
                        I::Add => "arith.addi",
                        I::Sub => "arith.subi",
                        I::Mul => "arith.muli",
                        I::Div => "arith.divsi",
                        I::Mod => "arith.remsi",
                        I::Pow => "math.ipowi",
                        I::UDiv => "arith.divui",
                        I::UMod => "arith.remui",
                    }
                } else {
                    return Err(invalid("BinaryF requires two Float operands"));
                };
                self.build_and_store(values, *dst, name, &operands, &[ty], location)?;
            }
            Instruction::Ret { value } => {
                let val = values.get(*value)?;
                if values.result_type != Some(val.r#type()) {
                    return Err(VbcMlirError::MlirBuildFailed {
                        op: "Ret".into(),
                        reason: format!(
                            "r{} has type {}, expected {}",
                            value.0,
                            val.r#type(),
                            values
                                .result_type
                                .map_or_else(|| "Unit".to_owned(), |ty| ty.to_string())
                        ),
                    });
                }
                block.append_operation(func::r#return(&[val], location));
            }
            Instruction::RetV => {
                if let Some(ty) = values.result_type {
                    return Err(VbcMlirError::MlirBuildFailed {
                        op: "RetV".into(),
                        reason: format!("missing return value of type {ty}"),
                    });
                }
                block.append_operation(func::r#return(&[], location));
            }

            // Filtering host functions belongs to lower_module. Once inside a
            // selected function, a skipped write could return a stale SSA value
            // through the direct API even before the CLI checks the partition.
            // Async copy and free use this length-prefixed carrier, not
            // the legacy structured instructions. Never turn an unknown
            // stream operation into a synchronous operation.
            Instruction::GpuExtended { sub_op, .. } => {
                self.stats.unhandled_gpu_extended += 1;
                return Err(VbcMlirError::UnsupportedInstruction {
                    opcode,
                    name: format!("GpuExtended sub_op=0x{sub_op:02X}"),
                });
            }
            _ => {
                self.stats.skipped_cpu_ops += 1;
                let name = match instr {
                    Instruction::ArithExtended { sub_op, .. } => {
                        carrier_name(Opcode::ArithExtended, Some(*sub_op)).into()
                    }
                    Instruction::TensorExtended { sub_op, operands } => {
                        rejected_tensor(*sub_op, operands).into()
                    }
                    _ => Opcode::from_byte(opcode)
                        .map_or("unknown", Opcode::mnemonic)
                        .into(),
                };
                return Err(VbcMlirError::UnsupportedInstruction { opcode, name });
            }
        }
        self.stats.mlir_ops_generated += 1;
        Ok(())
    }
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gpu_lowering_config_default() {
        let config = GpuLoweringConfig::default();
        assert_eq!(config.target, GpuTarget::Cuda);
        assert!(config.enable_tensor_cores);
    }

    #[test]
    fn test_gpu_target_dialect() {
        assert_eq!(GpuTarget::Cuda.dialect(), "nvvm");
        assert_eq!(GpuTarget::Rocm.dialect(), "rocdl");
        assert_eq!(GpuTarget::Vulkan.dialect(), "spirv");
    }

    #[test]
    fn test_gpu_target_memory_space() {
        assert_eq!(GpuTarget::Cuda.memory_space(), 1);
        assert_eq!(GpuTarget::Vulkan.memory_space(), 0);
    }

    #[test]
    fn test_gpu_lowering_stats() {
        let mut stats = GpuLoweringStats::default();
        stats.instructions_processed = 100;
        stats.tensor_ops = 60;
        assert!((stats.tensor_op_ratio() - 0.6).abs() < 0.001);
    }

    #[test]
    fn meta_pin_gpu_target_round_trip_unique_and_classification() {
        assert_eq!(GpuTarget::ALL.len(), 4);
        for v in GpuTarget::ALL {
            let s = v.as_str();
            assert_eq!(
                GpuTarget::from_str(s),
                Some(*v),
                "GpuTarget::{:?}: '{}' must round-trip",
                v,
                s
            );
        }
        // Triple table — preserved verbatim from legacy. These
        // strings are load-bearing for MLIR target setup.
        assert_eq!(GpuTarget::Cuda.target_triple(), "nvptx64-nvidia-cuda");
        assert_eq!(GpuTarget::Rocm.target_triple(), "amdgpu-amd-amdhsa");
        assert_eq!(GpuTarget::Vulkan.target_triple(), "spirv64-unknown-vulkan");
        assert_eq!(GpuTarget::Metal.target_triple(), "air64-apple-macos");
        // Dialect table — also load-bearing (MLIR pass routing).
        assert_eq!(GpuTarget::Cuda.dialect(), "nvvm");
        assert_eq!(GpuTarget::Rocm.dialect(), "rocdl");
        assert_eq!(GpuTarget::Vulkan.dialect(), "spirv");
        assert_eq!(GpuTarget::Metal.dialect(), "metal");
        // Memory-space partition: 2 device-memory targets (Cuda/
        // Rocm at space=1) + 2 host-shared targets (Vulkan/Metal
        // at space=0). A wrong classification here would silently
        // miscompile memref attributes.
        let device_count = GpuTarget::ALL
            .iter()
            .filter(|v| v.memory_space() == 1)
            .count();
        let host_count = GpuTarget::ALL
            .iter()
            .filter(|v| v.memory_space() == 0)
            .count();
        assert_eq!(device_count, 2);
        assert_eq!(host_count, 2);
        // Triples and dialects are unique across variants.
        let triples: Vec<&str> = GpuTarget::ALL.iter().map(|v| v.target_triple()).collect();
        let mut t = triples.clone();
        t.sort();
        t.dedup();
        assert_eq!(t.len(), triples.len());
        let dialects: Vec<&str> = GpuTarget::ALL.iter().map(|v| v.dialect()).collect();
        let mut d = dialects.clone();
        d.sort();
        d.dedup();
        assert_eq!(d.len(), dialects.len());
    }
}
