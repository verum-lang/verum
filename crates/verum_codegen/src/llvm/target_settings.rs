//! One explicit CPU/feature selection for reflection, lowering and emission.
use super::error::{LlvmLoweringError, Result};
use verum_common::Text;
use verum_llvm::{
    OptimizationLevel,
    context::Context,
    targets::{CodeModel, RelocMode, Target, TargetMachine, TargetTriple},
};

/// Owned target settings; no leaked host strings or architecture-name heuristics.
#[derive(Debug, Clone)]
pub struct TargetSettings {
    /// LLVM target triple.
    pub triple: Text,
    /// CPU name; empty selects the target's default CPU.
    pub cpu: Text,
    /// Explicit LLVM feature toggles.
    pub features: Text,
}

impl TargetSettings {
    /// A native invocation uses its detected host CPU. An explicit target uses
    /// LLVM's target defaults unless the caller supplies CPU/features.
    pub fn resolve(
        triple: Option<&str>,
        cpu: Option<&str>,
        features: Option<&str>,
    ) -> Result<Self> {
        let host = TargetMachine::get_default_triple();
        let host = host
            .as_str()
            .to_str()
            .map_err(|_| LlvmLoweringError::internal("invalid LLVM host triple"))?;
        let native = triple.is_none();
        let triple = triple.unwrap_or(host);
        if cpu == Some("native") && triple != host {
            return Err(LlvmLoweringError::unsupported(
                "native CPU requested for a different target",
            ));
        }
        let use_host = cpu == Some("native") || (native && cpu.is_none());
        let cpu = if use_host {
            TargetMachine::get_host_cpu_name()
                .to_str()
                .map_err(|_| LlvmLoweringError::internal("invalid LLVM CPU name"))?
                .into()
        } else {
            cpu.unwrap_or("").into()
        };
        let features = if features.is_none() && use_host {
            TargetMachine::get_host_cpu_features()
                .to_str()
                .map_err(|_| LlvmLoweringError::internal("invalid LLVM CPU features"))?
                .into()
        } else {
            features.unwrap_or("").into()
        };
        Ok(Self {
            triple: triple.into(),
            cpu,
            features,
        })
    }

    /// Construct a validated machine using the same selection as code emission.
    pub fn machine(&self) -> Result<TargetMachine> {
        self.machine_with_options(OptimizationLevel::None, RelocMode::Default)
    }

    /// Construct the same validated target with explicit native emission options.
    pub fn machine_with_options(
        &self,
        level: OptimizationLevel,
        relocation: RelocMode,
    ) -> Result<TargetMachine> {
        for (field, value) in [
            ("target triple", &self.triple),
            ("CPU", &self.cpu),
            ("features", &self.features),
        ] {
            if value.as_str().contains('\0') {
                return Err(LlvmLoweringError::unsupported(format!(
                    "interior NUL in {field}"
                )));
            }
        }
        // Interpreter layout and capability queries need a real machine,
        // but registering every backend touches unrelated code pages on
        // the first invocation. Only an exact LLVM host triple qualifies.
        // An explicit CPU or feature set still goes through validation below.
        if self.triple.as_bytes() == TargetMachine::get_default_triple().as_str().to_bytes() {
            static NATIVE: std::sync::OnceLock<std::result::Result<(), Text>> =
                std::sync::OnceLock::new();
            NATIVE
                .get_or_init(|| {
                    Target::initialize_native(&verum_llvm::targets::InitializationConfig::default())
                        .map_err(Text::from)
                })
                .clone()
                .map_err(LlvmLoweringError::internal)?;
        } else {
            super::target_triple::initialize_targets();
        }
        let triple = TargetTriple::create(&self.triple);
        let target = Target::from_triple(&triple)
            .map_err(|error| LlvmLoweringError::unsupported(error.to_string()))?;
        if !target.validate_subtarget(&triple, &self.cpu, &self.features) {
            return Err(LlvmLoweringError::unsupported(format!(
                "invalid CPU/features for target {}: {} / {}",
                self.triple, self.cpu, self.features
            )));
        }
        target
            .create_target_machine(
                &triple,
                &self.cpu,
                &self.features,
                level,
                relocation,
                CodeModel::Default,
            )
            .ok_or_else(|| LlvmLoweringError::unsupported("target has no machine backend"))
    }

    /// Obtain the declared ABI without consulting a host primitive or CPU feature table.
    pub fn layout(&self) -> Result<verum_vbc::target_layout::TargetLayout> {
        Self::machine_layout(&self.machine()?, &Context::create())
    }

    /// Use the selected machine's own DataLayout, including LLVM's program
    /// address-space marker P<n>. Its absence denotes address space zero.
    pub fn machine_layout(
        machine: &TargetMachine,
        context: &Context,
    ) -> Result<verum_vbc::target_layout::TargetLayout> {
        use verum_llvm::AddressSpace;
        use verum_vbc::target_layout::TargetLayout;
        let data = machine.get_target_data();
        let space = Self::program_address_space(&data)?;
        let pointer = |space| {
            let ty = context.ptr_type(space);
            (data.get_store_size(&ty), data.get_abi_alignment(&ty))
        };
        TargetLayout::new(
            pointer(AddressSpace::default()),
            pointer(space),
            [
                data.get_abi_alignment(&context.i8_type()),
                data.get_abi_alignment(&context.i16_type()),
                data.get_abi_alignment(&context.i32_type()),
                data.get_abi_alignment(&context.i64_type()),
                data.get_abi_alignment(&context.i128_type()),
            ],
            [
                data.get_abi_alignment(&context.f32_type()),
                data.get_abi_alignment(&context.f64_type()),
            ],
            data.get_abi_alignment(&context.struct_type(&[], false)),
        )
        .map_err(LlvmLoweringError::unsupported)
    }

    pub(super) fn program_address_space(
        data: &verum_llvm::targets::TargetData,
    ) -> Result<verum_llvm::AddressSpace> {
        use verum_llvm::AddressSpace;
        let text = data.get_data_layout();
        let space = text
            .as_str()
            .to_str()
            .map_err(|_| LlvmLoweringError::unsupported("non-UTF8 machine DataLayout"))?
            .split('-')
            .find_map(|entry| entry.strip_prefix('P'))
            .map(|token| {
                token
                    .parse::<u32>()
                    .ok()
                    .and_then(|n| AddressSpace::try_from(n).ok())
                    .ok_or_else(|| {
                        LlvmLoweringError::unsupported(
                            "invalid program address space in DataLayout",
                        )
                    })
            })
            .transpose()?
            .unwrap_or_default();
        Ok(space)
    }

    /// Immutable VM facts from the selected machine, not the VM's build host.
    pub fn capabilities(&self) -> Result<verum_vbc::target::TargetCapabilities> {
        let machine = self.machine()?;
        let context = Context::create();
        let module = context.create_module("target_capabilities");
        module.set_triple(&TargetTriple::create(&self.triple));
        let function = module.add_function(
            "target_capabilities",
            context.void_type().fn_type(&[], false),
            None,
        );
        let info = machine
            .subtarget_info(function)
            .ok_or_else(|| LlvmLoweringError::unsupported("target has no capability metadata"))?;
        Ok(verum_vbc::target::TargetCapabilities {
            triple: self.triple.clone(),
            max_atomic_bits: info.max_atomic_bits,
            layout: Self::machine_layout(&machine, &context)?,
            features: info.features,
        })
    }
}
