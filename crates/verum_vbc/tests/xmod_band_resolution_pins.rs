//! **T0144 — CROSS-MODULE-CALL identity pins.**
//!
//! The campaign invariant: a cross-module call has exactly ONE
//! resolution authority — the carried-fact band map
//! (`VbcModule::resolve_external_bands` → `resolve_band_id`) — and a
//! reference that authority cannot resolve dies LOUD **naming the
//! qualified callee**.  It must never silently become "whatever
//! function occupies the raw number" (the
//! `Deque.reallocate → AdjacencyList.add_edge` misroute class), and it
//! must never surface as a bare sentinel integer the reader cannot map
//! back to a call site.
//!
//! Pinned here:
//!  1. the authority RESOLVES a band reference to the concrete body,
//!     and `resolved_function_id` is the single normalisation entry
//!     point every consumer goes through;
//!  2. a deliberately-ORPHANED band call (recorded name, no body) dies
//!     with a diagnostic that CONTAINS the qualified callee name;
//!  3. the same orphan stays lenient-skippable inside a `__tls_init_*`
//!     ctor (the CTOR-UNWIND contract that keeps one unresolved static
//!     from aborting an entire test file).

use std::sync::Arc;
use verum_vbc::archive::ArchiveBuilder;
use verum_vbc::bytecode;
use verum_vbc::deserialize::deserialize_module_validated;
use verum_vbc::instruction::{Instruction, Reg, RegRange};
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule, XMOD_CALL_ID_BAND_BASE};
use verum_vbc::serialize::serialize_archive_member;
use verum_vbc::stub_ranges::{REMAP_POISON_ID, STAGE1_BASE};

/// The qualified spelling the precompile records for the cross-module
/// callee — the string the diagnostic must surface.
const ORPHAN_CALLEE: &str = "core.collections.pruned.orphan_callee";

fn encode(instructions: &[Instruction]) -> Vec<u8> {
    let mut bc = Vec::new();
    for instr in instructions {
        bytecode::encode_instruction(instr, &mut bc);
    }
    bc
}

/// `main` calls a band id recorded in `external_function_names` under
/// [`ORPHAN_CALLEE`].  `with_body` decides whether a real body for that
/// name exists in the table — i.e. whether the authority can resolve it.
fn build_module(with_body: bool) -> VbcModule {
    let mut module = VbcModule::new("xmod_band_resolution_pins".to_string());
    let band_id = XMOD_CALL_ID_BAND_BASE + 6;

    let main_body = encode(&[
        Instruction::Call {
            dst: Reg(0),
            func_id: band_id,
            args: RegRange {
                start: Reg(0),
                count: 0,
            },
        },
        Instruction::Ret { value: Reg(0) },
    ]);
    // The resolvable target: `LoadSmallI 42; Ret`.
    let callee_body = encode(&[
        Instruction::LoadSmallI {
            dst: Reg(0),
            value: 42,
        },
        Instruction::Ret { value: Reg(0) },
    ]);

    let main_name = module.intern_string("main");
    let mut main_desc = FunctionDescriptor::new(main_name);
    main_desc.id = FunctionId(0);
    main_desc.bytecode_offset = 0;
    main_desc.bytecode_length = main_body.len() as u32;
    main_desc.register_count = 8;
    module.functions.push(main_desc);

    let mut bc = main_body.clone();
    if with_body {
        let callee_name = module.intern_string(ORPHAN_CALLEE);
        let mut callee_desc = FunctionDescriptor::new(callee_name);
        callee_desc.id = FunctionId(1);
        callee_desc.bytecode_offset = main_body.len() as u32;
        callee_desc.bytecode_length = callee_body.len() as u32;
        callee_desc.register_count = 8;
        module.functions.push(callee_desc);
        bc.extend_from_slice(&callee_body);
    }
    module.bytecode = bc;

    // The precompile's authoritative record: THIS band id, in THIS
    // module's bodies, is a cross-module call to ORPHAN_CALLEE.
    let name_sid = module.intern_string(ORPHAN_CALLEE);
    module
        .external_function_names
        .push((FunctionId(band_id), name_sid));
    module
}

#[test]
fn named_imports_are_relocatable_but_never_executable() {
    let module = build_module(false);
    for mut builder in [
        ArchiveBuilder::new(),
        ArchiveBuilder::new().with_compression(),
    ] {
        builder.add_module("caller", &module, &[]).unwrap();
        let member = builder.finish().load_module("caller").unwrap();
        assert_eq!(
            member.external_function_names,
            module.external_function_names
        );
        assert!(member.resolved_band_map.is_empty());
        assert!(verum_vbc::validate::validate_module(&member).is_err());
    }
    let raw = serialize_archive_member(&module).unwrap();
    assert!(deserialize_module_validated(&raw).is_err());
}

fn member_result(module: &VbcModule) -> Result<VbcModule, verum_vbc::error::VbcError> {
    let mut builder = ArchiveBuilder::new().with_compression();
    builder.add_module("caller", module, &[]).unwrap();
    builder.finish().load_module("caller")
}

fn replace_call(module: &mut VbcModule, id: u32, dst: u16, count: u8) {
    let encoded = encode(&[Instruction::Call {
        dst: Reg(dst),
        func_id: id,
        args: RegRange {
            start: Reg(0),
            count,
        },
    }]);
    module.bytecode[..encoded.len()].copy_from_slice(&encoded);
}

#[test]
fn member_imports_require_one_valid_record_and_cannot_mask_bad_local_calls() {
    let band = XMOD_CALL_ID_BAND_BASE + 6;
    let mut staged = build_module(false);
    staged.external_function_names[0].0 = FunctionId(STAGE1_BASE);
    replace_call(&mut staged, STAGE1_BASE, 0, 0);
    member_result(&staged).unwrap();
    let mut missing = build_module(false);
    missing.external_function_names.clear();
    assert!(member_result(&missing).is_err());
    for id in [0, 17, REMAP_POISON_ID, u32::MAX] {
        let mut bad = build_module(false);
        bad.external_function_names[0].0 = FunctionId(id);
        replace_call(&mut bad, id, 0, 0);
        assert!(member_result(&bad).is_err(), "id {id:#x}");
    }
    for name in ["", " ", "name\0other", " name"] {
        let mut bad = build_module(false);
        bad.external_function_names[0].1 = bad.intern_string(name);
        assert!(member_result(&bad).is_err(), "symbol {name:?}");
    }
    let mut dangling = build_module(false);
    dangling.external_function_names[0].1.0 = u32::MAX;
    assert!(member_result(&dangling).is_err());
    for name in [ORPHAN_CALLEE, "other.symbol"] {
        let mut duplicate = build_module(false);
        let sid = duplicate.intern_string(name);
        duplicate
            .external_function_names
            .push((FunctionId(band), sid));
        assert!(member_result(&duplicate).is_err());
    }
    let mut ambiguous = build_module(true);
    ambiguous.functions[0].name = ambiguous.functions[1].name;
    assert!(member_result(&ambiguous).is_err());
    let mut arity = build_module(true);
    replace_call(&mut arity, band, 0, 1);
    assert!(
        member_result(&arity)
            .unwrap_err()
            .to_string()
            .contains("arity")
    );
    let mut registers = build_module(false);
    replace_call(&mut registers, band, 9, 0);
    assert!(
        member_result(&registers)
            .unwrap_err()
            .to_string()
            .contains("register")
    );
}

#[test]
fn disassembly_can_locate_a_bad_instruction_that_linking_must_reject() {
    let mut broken = build_module(false);
    broken.bytecode[0] = 0xff;
    let mut builder = ArchiveBuilder::new().with_compression();
    builder.add_module("caller", &broken, &[]).unwrap();
    let archive = builder.finish();
    assert_eq!(
        archive.inspect_module_by_index(0).unwrap().bytecode,
        broken.bytecode
    );
    assert!(archive.load_module_by_index(0).is_err());
}

#[test]
fn an_intact_archive_hash_never_authorizes_a_broken_inner_hash() {
    for index in [72, 80] {
        let mut raw = serialize_archive_member(&build_module(false)).unwrap();
        // VBC content and dependency fingerprints, respectively. Build
        // the outer index after corruption to isolate the inner checks.
        raw[index] ^= 1;
        let mut builder = ArchiveBuilder::new();
        builder.add_module_data("caller", raw, &[]).unwrap();
        let archive = builder.finish();
        assert!(archive.inspect_module_by_index(0).is_err());
        let error = archive.load_module("caller").unwrap_err();
        assert!(error.to_string().contains("hash mismatch"), "{error}");
    }
}

#[test]
fn band_reference_resolves_through_the_one_authority() {
    let mut module = build_module(true);
    let unresolved = module.resolve_external_bands();
    assert!(
        unresolved.is_empty(),
        "a band id whose named body IS in the table must resolve; unresolved={:?}",
        unresolved
    );

    let band_id = XMOD_CALL_ID_BAND_BASE + 6;
    assert_eq!(
        module.resolve_band_id(band_id),
        Some(FunctionId(1)),
        "the authority must map the band id onto the concrete body"
    );
    // The ONE normalisation entry point every call-resolving consumer
    // uses: band ids translate, ordinary ids pass through untouched.
    assert_eq!(module.resolved_function_id(band_id), FunctionId(1));
    assert_eq!(module.resolved_function_id(0), FunctionId(0));

    // ...and dispatch actually reaches the body (no misroute).
    let mut interp = Interpreter::new(Arc::new(module));
    let v = interp
        .execute_function(FunctionId(0))
        .expect("resolved band call must dispatch to the recorded callee");
    assert_eq!(v.as_i64(), 42);
}

#[test]
fn strict_validation_checks_the_declared_target_of_a_symbolic_call() {
    use verum_vbc::validate::validate_module;
    fn load(with_body: bool) -> VbcModule {
        let bytes = verum_vbc::serialize::serialize_module(&build_module(with_body)).unwrap();
        verum_vbc::deserialize::deserialize_module(&bytes).unwrap()
    }
    fn invalid_reference(error: &verum_vbc::VbcError, id: u32) -> bool {
        match error {
            verum_vbc::VbcError::InvalidFunctionId(found) => *found == id,
            verum_vbc::VbcError::MultipleErrors(errors) => {
                errors.iter().any(|e| invalid_reference(e, id))
            }
            _ => false,
        }
    }
    let loaded = load(true);
    validate_module(&loaded).expect("wire loader re-establishes the same target");

    let band = XMOD_CALL_ID_BAND_BASE + 6;
    let mut wrong_arity = loaded.clone();
    let call = encode(&[Instruction::Call {
        dst: Reg(0),
        func_id: band,
        args: RegRange {
            start: Reg(0),
            count: 1,
        },
    }]);
    wrong_arity.bytecode[..call.len()].copy_from_slice(&call);
    assert!(
        validate_module(&wrong_arity)
            .unwrap_err()
            .to_string()
            .contains("arity")
    );

    let mut forged = loaded.clone();
    forged.resolved_band_map.insert(band, FunctionId(0));
    assert!(invalid_reference(
        &validate_module(&forged).unwrap_err(),
        band
    ));

    let mut uncarried = loaded.clone();
    uncarried.external_function_names.clear();
    assert!(invalid_reference(
        &validate_module(&uncarried).unwrap_err(),
        band
    ));

    let mut ambiguous = loaded.clone();
    ambiguous.functions[0].name = ambiguous.functions[1].name;
    assert!(invalid_reference(
        &validate_module(&ambiguous).unwrap_err(),
        band
    ));

    let mut empty = loaded.clone();
    empty.functions[1].bytecode_length = 0;
    assert!(invalid_reference(
        &validate_module(&empty).unwrap_err(),
        band
    ));

    let mut conflicting = loaded.clone();
    let other = conflicting.functions[0].name;
    conflicting
        .external_function_names
        .push((FunctionId(band), other));
    assert!(invalid_reference(
        &validate_module(&conflicting).unwrap_err(),
        band
    ));

    let mut renamed = loaded.clone();
    let foreign = renamed.intern_string("different.owner.orphan_callee");
    renamed.external_function_names[0].1 = foreign;
    renamed.resolve_external_bands();
    assert!(invalid_reference(
        &validate_module(&renamed).unwrap_err(),
        band
    ));

    assert!(invalid_reference(
        &validate_module(&load(false)).unwrap_err(),
        band
    ));
}

#[test]
fn orphaned_band_call_dies_loud_naming_the_qualified_callee() {
    let mut module = build_module(false);
    let unresolved = module.resolve_external_bands();
    assert_eq!(
        unresolved.len(),
        1,
        "an orphaned band reference must be REPORTED unresolved, not silently dropped"
    );
    assert_eq!(unresolved[0].1, ORPHAN_CALLEE);

    let mut interp = Interpreter::new(Arc::new(module));
    let err = interp
        .execute_function(FunctionId(0))
        .expect_err("an orphaned band call must never dispatch to an arbitrary function");
    let rendered = format!("{}", err);
    assert!(
        rendered.contains(ORPHAN_CALLEE),
        "the diagnostic must NAME the qualified callee (never a bare sentinel id); got: {}",
        rendered
    );
}

#[test]
fn orphaned_band_call_in_tls_ctor_stays_lenient() {
    // CTOR-UNWIND contract: naming the callee must not turn a crashed
    // `__tls_init_*` ctor into a fatal error — one unresolved static
    // may not abort every test in the file.
    let mut module = build_module(false);
    let ctor_body = encode(&[
        Instruction::Call {
            dst: Reg(0),
            func_id: XMOD_CALL_ID_BAND_BASE + 6,
            args: RegRange {
                start: Reg(0),
                count: 0,
            },
        },
        Instruction::Ret { value: Reg(0) },
    ]);
    let ctor_name = module.intern_string("__tls_init_PINNED");
    let mut ctor_desc = FunctionDescriptor::new(ctor_name);
    ctor_desc.id = FunctionId(module.functions.len() as u32);
    ctor_desc.bytecode_offset = module.bytecode.len() as u32;
    ctor_desc.bytecode_length = ctor_body.len() as u32;
    ctor_desc.register_count = 8;
    let ctor_id = ctor_desc.id;
    module.functions.push(ctor_desc);
    module.bytecode.extend_from_slice(&ctor_body);
    module.global_ctors.push((ctor_id, 65535));
    let _ = module.resolve_external_bands();

    let mut interp = Interpreter::new(Arc::new(module));
    interp
        .run_global_ctors()
        .expect("an unresolved band call inside a TLS ctor must be lenient-skipped");
    assert_eq!(
        interp.state.call_stack.depth(),
        0,
        "the lenient skip must unwind the crashed ctor's frames"
    );
}
