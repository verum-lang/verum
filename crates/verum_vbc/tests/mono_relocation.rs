//! Both the optimized byte stream and the native merger's instruction view must
//! preserve the producer's control-flow graph through specialization.
use verum_vbc::{
    bytecode::{decode_relocatable, encode_instructions, encode_instructions_with_fixup},
    instruction::{BinaryIntOp, Instruction as I, Reg},
    interpreter::Interpreter,
    module::{FunctionDescriptor, FunctionId, VbcModule},
    mono::{
        BytecodeSpecializer, InstantiationGraph, InstantiationRequest, ModuleMerger,
        MonoPhaseConfig, MonomorphizationPhase, MonomorphizationResolver, SourceLocation,
        SpecializationOptimizer, TypeSubstitution,
    },
    types::{TypeId, TypeParamDescriptor, TypeParamId, TypeRef},
};

fn switch(default_offset: i32, case: i32) -> I {
    I::Switch {
        value: Reg(0),
        default_offset,
        cases: [(7, case)].into(),
    }
}

fn guard(deopt_offset: i32) -> I {
    I::Guard {
        reg: Reg(0),
        expected_type: TypeId::INT.0,
        deopt_offset,
    }
}

fn product() -> I {
    I::BinaryI {
        op: BinaryIntOp::Mul,
        dst: Reg(3),
        a: Reg(1),
        b: Reg(2),
    }
}

fn generic(body: &[I]) -> VbcModule {
    let mut module = VbcModule::new("mono_relocation".into());
    let mut f = FunctionDescriptor::new(module.intern_string("choose"));
    f.is_generic = true;
    f.has_source_body = true;
    f.register_count = 4;
    f.type_params.push(TypeParamDescriptor {
        id: TypeParamId(0),
        ..Default::default()
    });
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.bytecode_length = encode_instructions_with_fixup(body, &mut module.bytecode) as u32;
    module.add_function(f);
    module.header.function_table_count = 1;
    module
}

fn through_phase(body: &[I], optimize: bool) -> (VbcModule, FunctionId) {
    let args = [TypeRef::Concrete(TypeId::INT)];
    let mut graph = InstantiationGraph::new();
    graph.record_instantiation(FunctionId(0), args.to_vec(), SourceLocation::default());
    let config = MonoPhaseConfig {
        optimize,
        ..MonoPhaseConfig::minimal()
    };
    let module = MonomorphizationPhase::new(config)
        .execute(generic(body), &graph)
        .unwrap()
        .module;
    let id = module
        .specialized_function_id(FunctionId(0), &args)
        .unwrap();
    (module, id)
}

#[test]
fn disabled_optimizer_preserves_switch_destinations() {
    let module = generic(&[switch(1, 2), I::RetV, I::RetV]);
    let output = SpecializationOptimizer::disabled()
        .optimize(module.bytecode.clone())
        .unwrap();
    assert_eq!(output, module.bytecode);
}

#[test]
fn disabled_optimizer_preserves_guard_destination() {
    let module = generic(&[guard(1), I::RetV]);
    let output = SpecializationOptimizer::disabled()
        .optimize(module.bytecode.clone())
        .unwrap();
    assert_eq!(output, module.bytecode);
}

fn check_phase(optimize: bool) {
    for (selector, expected) in [(0, 35), (7, 73)] {
        // The case and guard skip the multiplication. Its folded spelling is
        // shorter, so preserving the original byte deltas would be wrong.
        let mut body = [
            I::LoadI {
                dst: Reg(0),
                value: selector,
            },
            switch(1, 6),
            guard(5),
            I::LoadI {
                dst: Reg(1),
                value: 5,
            },
            I::LoadI {
                dst: Reg(2),
                value: 7,
            },
            product(),
            I::Ret { value: Reg(3) },
            I::LoadI {
                dst: Reg(3),
                value: 73,
            },
            I::Ret { value: Reg(3) },
        ];
        let (module, id) = through_phase(&body, optimize);
        if optimize {
            body[5] = I::LoadI {
                dst: Reg(3),
                value: 35,
            };
        }
        let f = module.get_function(id).unwrap();
        assert_eq!(f.instructions.as_deref(), Some(body.as_slice()));
        let start = f.bytecode_offset as usize;
        let bytes = &module.bytecode[start..start + f.bytecode_length as usize];
        assert_eq!(decode_relocatable(bytes).unwrap(), body);
        let mut vm = Interpreter::new(module.into());
        vm.state.config.max_instructions = 32;
        assert_eq!(
            vm.execute_function(id).unwrap().try_as_i64(),
            Some(expected)
        );
    }
}

#[test]
fn merged_views_and_execution_agree_after_a_size_changing_fold() {
    check_phase(true);
}

#[test]
fn merged_views_and_execution_agree_without_optimization() {
    check_phase(false);
}

#[test]
fn backward_edges_crossing_a_fold_keep_their_original_targets() {
    let mut body = [
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::LoadI {
            dst: Reg(1),
            value: 5,
        },
        I::LoadI {
            dst: Reg(2),
            value: 7,
        },
        product(),
        guard(-4),
        switch(1, -4),
        I::Ret { value: Reg(3) },
    ];
    let (module, id) = through_phase(&body, true);
    body[3] = I::LoadI {
        dst: Reg(3),
        value: 35,
    };
    assert_eq!(
        module.get_function(id).unwrap().instructions.as_deref(),
        Some(body.as_slice())
    );
}

#[test]
fn merger_preserves_end_sentinel() {
    let body = [I::Jmp { offset: 1 }];
    let (module, id) = through_phase(&body, false);
    assert_eq!(
        module.get_function(id).unwrap().instructions.as_deref(),
        Some(body.as_slice())
    );
}

#[test]
fn a_join_does_not_inherit_constants_from_the_fallthrough_path() {
    let body = [
        I::LoadI {
            dst: Reg(1),
            value: 6,
        },
        I::LoadI {
            dst: Reg(2),
            value: 7,
        },
        I::Jmp { offset: 3 },
        I::LoadI {
            dst: Reg(1),
            value: 5,
        },
        I::LoadI {
            dst: Reg(2),
            value: 7,
        },
        product(),
        I::Ret { value: Reg(3) },
    ];
    let (module, id) = through_phase(&body, true);
    let mut vm = Interpreter::new(module.into());
    vm.state.config.max_instructions = 32;
    assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(42));
}

#[test]
fn optimizer_rejects_mid_operand_destinations_before_folding() {
    for mut opt in [
        SpecializationOptimizer::new(),
        SpecializationOptimizer::disabled(),
    ] {
        for bad in [switch(1, 0), switch(0, 1), guard(1)] {
            let mut wire = Default::default();
            encode_instructions(&[I::RetV, bad, I::Ret { value: Reg(0) }], &mut wire);
            assert!(matches!(
                opt.optimize(wire),
                Err(verum_vbc::mono::SpecializationError::InvalidBytecode { offset: 1, .. })
            ));
            assert_eq!(opt.stats.iterations, 0);
        }
    }
}

#[test]
fn merger_rejects_mid_operand_destinations() {
    for bad in [switch(1, 0), switch(0, 1), guard(1)] {
        let module = generic(&[I::RetV]);
        let args = [TypeRef::Concrete(TypeId::INT)];
        let graph = InstantiationGraph::new();
        let substitution = TypeSubstitution::from_function(&module.functions[0], &args).unwrap();
        let mut spec = BytecodeSpecializer::new(&module, &substitution, &graph)
            .specialize(&module.functions[0], &args)
            .unwrap();
        spec.bytecode.clear();
        // These operands are raw byte displacements. +1 enters the Ret operand.
        encode_instructions(&[bad, I::Ret { value: Reg(0) }], &mut spec.bytecode);
        let request =
            InstantiationRequest::new(FunctionId(0), args.into(), SourceLocation::default());
        let merger = ModuleMerger::new(
            module,
            None,
            [(request, spec)].into(),
            MonomorphizationResolver::new(),
        );
        assert!(matches!(
            merger.merge(),
            Err(verum_vbc::mono::MergeError::InvalidFunctionBody {
                function_id: FunctionId(0),
                ..
            })
        ));
    }
}

#[test]
fn merger_rejects_invalid_index_even_when_it_would_be_a_valid_byte_delta() {
    // The target at index 3 is outside this two-op body. If left in bytes,
    // +3 would instead look like the legal end sentinel after the LoadI.
    let mut module = generic(&[]);
    module.functions[0].instructions = Some(
        [
            I::Jmp { offset: 3 },
            I::LoadI {
                dst: Reg(0),
                value: 1,
            },
        ]
        .into(),
    );
    let merger = ModuleMerger::new(
        module,
        None,
        Default::default(),
        MonomorphizationResolver::new(),
    );
    assert!(matches!(
        merger.merge(),
        Err(verum_vbc::mono::MergeError::InvalidFunctionBody {
            function_id: FunctionId(0),
            ..
        })
    ));
}

#[test]
fn owned_program_moves_both_the_rewritten_caller_and_unchanged_generic_body() {
    use verum_vbc::{
        instruction::RegRange,
        module::{Constant, ModuleDependency, SourceMap, XMOD_CALL_ID_BAND_BASE},
        mono::{monomorphize_minimal, program_instantiations},
        types::TypeDescriptor,
    };

    let body = [
        I::LoadI {
            dst: Reg(0),
            value: 37,
        },
        I::Ret { value: Reg(0) },
    ];
    let mut source = generic(&body);
    let template = FunctionId(0);
    let band = XMOD_CALL_ID_BAND_BASE;
    source.functions[0].id = template;
    source.functions[0].instructions = Some(body.clone().into());
    let name = source.functions[0].name;
    source
        .external_function_names
        .push((FunctionId(band), name));
    source.resolved_band_map.insert(band, template);

    let int = TypeRef::Concrete(TypeId::INT);
    let caller_body = [
        I::CallG {
            dst: Reg(0),
            func_id: band,
            type_args: [int.clone()].into(),
            args: RegRange {
                start: Reg(0),
                count: 0,
            },
        },
        I::Ret { value: Reg(0) },
    ];
    let mut main = FunctionDescriptor::new(source.intern_string("main"));
    main.id = FunctionId(1);
    main.has_source_body = true;
    main.return_type = int.clone();
    main.register_count = 1;
    main.bytecode_offset = source.bytecode.len() as u32;
    main.bytecode_length =
        encode_instructions_with_fixup(&caller_body, &mut source.bytecode) as u32;
    main.instructions = Some(caller_body.into());
    source.add_function(main);
    source.header.function_table_count = 2;

    source.types.push(TypeDescriptor::default());
    source.constants.push(Constant::Int(37));
    source.header.type_table_count = 1;
    source.header.constant_pool_count = 1;
    let file = source.intern_string("main.vr");
    source.source_map = Some(SourceMap {
        files: [file].into(),
        entries: Default::default(),
    });
    source
        .dependencies
        .push(ModuleDependency { name, hash: 73 });
    let graph = program_instantiations(&source, Some("main")).unwrap();
    assert_eq!(graph.len(), 1);
    let original = source.clone();
    let buffers = [0usize, 1].map(|i| source.functions[i].instructions.as_ref().unwrap().as_ptr());
    let types = source.types.as_ptr();
    let constants = source.constants.as_ptr();
    let files = source.source_map.as_ref().unwrap().files.as_ptr();
    let dependencies = source.dependencies.as_ptr();
    let externals = source.external_function_names.as_ptr();
    let output = monomorphize_minimal(source, &graph).unwrap().module;
    assert_eq!(output.types.as_ptr(), types);
    assert_eq!(output.constants.as_ptr(), constants);
    assert_eq!(output.source_map.as_ref().unwrap().files.as_ptr(), files);
    assert_eq!(output.dependencies.as_ptr(), dependencies);
    assert_eq!(output.external_function_names.as_ptr(), externals);
    for (f, ptr) in output.functions.iter().zip(buffers) {
        assert_eq!(f.instructions.as_ref().unwrap().as_ptr(), ptr);
    }
    let selected = output.specialized_function_id(template, &[int]).unwrap();
    assert_eq!(selected, FunctionId(2));
    assert_eq!(
        output.functions[0].instructions.as_deref(),
        Some(body.as_slice())
    );
    assert!(
        matches!(output.functions[1].instructions.as_ref().unwrap()[0],
        I::Call { func_id, .. } if func_id == selected.0)
    );
    assert!(output.functions[1].bytecode_length < original.functions[1].bytecode_length);
    for f in &output.functions {
        let start = f.bytecode_offset as usize;
        let raw = &output.bytecode[start..start + f.bytecode_length as usize];
        assert_eq!(
            decode_relocatable(raw).unwrap().as_slice(),
            f.instructions.as_deref().unwrap()
        );
    }
    let repeated = monomorphize_minimal(original, &graph).unwrap().module;
    assert_eq!(output.bytecode, repeated.bytecode);
    let mut vm = Interpreter::new(output.into());
    vm.state.config.max_instructions = 32;
    assert_eq!(
        vm.execute_function(FunctionId(1)).unwrap().try_as_i64(),
        Some(37)
    );
}
