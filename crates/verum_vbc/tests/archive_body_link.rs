//! Verified stdlib archive body-link table & identity rejection tests (T6605).
//!
//! Proves:
//! 1. Positive round-trip: build `.vbca`, build `ArchiveBodyLinkTable`, serialize/deserialize
//!    `"VBLN"`, verify and resolve immutable bytecode slices directly by reference.
//! 2. Negative controls (fail-closed):
//!    - Swapped / modified archive bytes -> `ArchiveDigestMismatch`
//!    - VBC ABI version mismatch -> `VbcAbiMismatch`
//!    - Archive format/flags mismatch -> `ArchiveFormatMismatch`
//!    - Member name/index mismatch -> `MemberMismatch`
//!    - Member content hash mismatch -> `MemberHashMismatch`
//!    - Tampered bytecode offset / length / register count / body digest -> `BodyIdentityMismatch`
//!    - Duplicate local FunctionId -> `DuplicateLocalFunction`
//!    - Truncated / trailing bytes / bad magic -> `MalformedTable`

use std::io::Cursor;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, Reg, VbcArchive, VbcModule,
    archive::{
        ArchiveBodyLinkTable, ArchiveBuilder, BodyLinkError, read_archive, write_archive,
    },
    bytecode::encode_instruction,
    module::ParamDescriptor,
    typed_facts::TypedExecutionFacts,
};

fn build_test_module(name: &str, ret_const: i8) -> VbcModule {
    let mut module = VbcModule::new(name.to_string());
    let fn_name = module.intern_string(&format!("{name}.answer"));
    let start = module.bytecode.len();
    encode_instruction(
        &Instruction::LoadSmallI {
            dst: Reg(0),
            value: ret_const,
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut module.bytecode);
    let len = module.bytecode.len() - start;
    module.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name: fn_name,
        params: vec![ParamDescriptor::default()].into(),
        register_count: 2,
        bytecode_offset: start as u32,
        bytecode_length: len as u32,
        ..Default::default()
    });
    module
}

fn make_archive_bytes(val_a: i8, val_b: i8) -> (Vec<u8>, VbcArchive) {
    let mut builder = ArchiveBuilder::stdlib();
    builder
        .add_module("core.alpha", &build_test_module("core.alpha", val_a), &[])
        .unwrap();
    builder
        .add_module("core.beta", &build_test_module("core.beta", val_b), &[])
        .unwrap();
    let archive = builder.finish();
    let mut buf = Vec::new();
    write_archive(&archive, &mut buf).unwrap();
    let reopened = read_archive(&mut Cursor::new(&buf)).unwrap();
    (buf, reopened)
}

#[test]
fn body_link_table_round_trips_and_resolves_immutable_archive_bodies() {
    let (bytes, archive) = make_archive_bytes(42, 99);
    let table = ArchiveBodyLinkTable::build(
        &bytes,
        &archive,
        &[
            (FunctionId(100), "core.alpha", FunctionId(0)),
            (FunctionId(101), "core.beta", FunctionId(0)),
        ],
    )
    .unwrap();

    // Deterministic binary wire round-trip.
    let wire = table.to_bytes();
    let decoded = ArchiveBodyLinkTable::from_bytes(&wire).unwrap();
    assert_eq!(decoded, table);

    // Resolve immutable slices directly from the verified archive.
    let resolved = decoded.verify_and_resolve(&bytes, &archive).unwrap();
    assert_eq!(resolved.len(), 2);
    let alpha = resolved.get(FunctionId(100)).unwrap();
    let beta = resolved.get(FunctionId(101)).unwrap();
    assert_eq!(alpha.member_name.as_str(), "core.alpha");
    assert_eq!(beta.member_name.as_str(), "core.beta");
    assert_eq!(alpha.register_count, 2);
    assert_eq!(alpha.param_count, 1);
    assert_ne!(alpha.bytecode.as_ref(), beta.bytecode.as_ref());
    assert!(!alpha.bytecode.is_empty());
}

#[test]
fn swapped_archive_version_offset_hash_and_signature_mismatches_fail_closed() {
    let (bytes, archive) = make_archive_bytes(7, 13);
    let (swapped_bytes, swapped_archive) = make_archive_bytes(7, 14);

    let base_table = ArchiveBodyLinkTable::build(
        &bytes,
        &archive,
        &[(FunctionId(500), "core.alpha", FunctionId(0))],
    )
    .unwrap();

    // 1. Swapped archive bytes MUST fail with ArchiveDigestMismatch.
    assert!(matches!(
        base_table.verify_and_resolve(&swapped_bytes, &swapped_archive),
        Err(BodyLinkError::ArchiveDigestMismatch { .. })
    ));

    // 2. VBC ABI version mismatch MUST fail closed.
    let mut bad_abi = base_table.clone();
    bad_abi.identity.vbc_minor = bad_abi.identity.vbc_minor.wrapping_sub(1);
    assert!(matches!(
        bad_abi.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::VbcAbiMismatch { .. })
    ));

    // 3. Archive format/flags mismatch MUST fail closed.
    let mut bad_flags = base_table.clone();
    bad_flags.identity.archive_flags ^= 0x1;
    assert!(matches!(
        bad_flags.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::ArchiveFormatMismatch { .. })
    ));

    // 4. Member index/name mismatch MUST fail closed.
    let mut bad_member = base_table.clone();
    bad_member.entries[0].member_index = 1; // points at core.beta instead of core.alpha
    assert!(matches!(
        bad_member.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::MemberMismatch { .. })
    ));

    // 5. Member content hash mismatch MUST fail closed.
    let mut bad_hash = base_table.clone();
    bad_hash.entries[0].member_content_hash ^= 0xDEAD_BEEF;
    assert!(matches!(
        bad_hash.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::MemberHashMismatch { .. })
    ));

    // 6. Bytecode offset mismatch MUST fail closed.
    let mut bad_offset = base_table.clone();
    bad_offset.entries[0].bytecode_offset += 1;
    assert!(matches!(
        bad_offset.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::BodyIdentityMismatch { .. })
    ));

    // 7. Bytecode length mismatch MUST fail closed.
    let mut bad_len = base_table.clone();
    bad_len.entries[0].bytecode_length += 1;
    assert!(matches!(
        bad_len.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::BodyIdentityMismatch { .. })
    ));

    // 8. Register count / signature mismatch MUST fail closed.
    let mut bad_regs = base_table.clone();
    bad_regs.entries[0].register_count += 1;
    assert!(matches!(
        bad_regs.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::BodyIdentityMismatch { .. })
    ));

    // 9. Body digest mismatch MUST fail closed.
    let mut bad_digest = base_table.clone();
    bad_digest.entries[0].body_digest[0] ^= 0xFF;
    assert!(matches!(
        bad_digest.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::BodyIdentityMismatch { .. })
    ));

    // 10. Duplicate local FunctionId MUST fail closed on build AND verify.
    assert!(matches!(
        ArchiveBodyLinkTable::build(
            &bytes,
            &archive,
            &[
                (FunctionId(500), "core.alpha", FunctionId(0)),
                (FunctionId(500), "core.beta", FunctionId(0)),
            ],
        ),
        Err(BodyLinkError::DuplicateLocalFunction(FunctionId(500)))
    ));
    let mut dup_table = base_table.clone();
    let entry_clone = dup_table.entries[0].clone();
    dup_table.entries.push(entry_clone);
    assert!(matches!(
        dup_table.verify_and_resolve(&bytes, &archive),
        Err(BodyLinkError::DuplicateLocalFunction(FunctionId(500)))
    ));

    // 11. Wire format corruption MUST fail closed.
    let wire = base_table.to_bytes();
    assert!(matches!(
        ArchiveBodyLinkTable::from_bytes(&wire[..wire.len() - 1]),
        Err(BodyLinkError::MalformedTable(_))
    ));
    let mut trailing = wire.clone();
    trailing.push(0);
    assert!(matches!(
        ArchiveBodyLinkTable::from_bytes(&trailing),
        Err(BodyLinkError::MalformedTable(_))
    ));
}

#[test]
fn execute_archive_linked_function_without_copying_bytecode_into_project_module() {
    use std::sync::Arc;
    use verum_vbc::{
        RegRange,
        instruction::BinaryIntOp,
        interpreter::{Interpreter, InterpreterError},
    };

    // 1. Build a stdlib `.vbca` archive containing `core.math.add_twice(a, b) = (a + b) + b`.
    let mut stdlib_mod = VbcModule::new("core.math".to_string());
    let fn_name = stdlib_mod.intern_string("core.math.add_twice");
    let s_start = stdlib_mod.bytecode.len();
    encode_instruction(
        &Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        &mut stdlib_mod.bytecode,
    );
    encode_instruction(
        &Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(2),
            a: Reg(2),
            b: Reg(1),
        },
        &mut stdlib_mod.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut stdlib_mod.bytecode);
    let s_len = stdlib_mod.bytecode.len() - s_start;
    stdlib_mod.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name: fn_name,
        params: vec![ParamDescriptor::default(), ParamDescriptor::default()].into(),
        register_count: 3,
        bytecode_offset: s_start as u32,
        bytecode_length: s_len as u32,
        ..Default::default()
    });

    let mut builder = ArchiveBuilder::stdlib();
    builder.add_module("core.math", &stdlib_mod, &[]).unwrap();
    let archive_obj = builder.finish();
    let mut archive_bytes = Vec::new();
    write_archive(&archive_obj, &mut archive_bytes).unwrap();
    let archive = read_archive(&mut Cursor::new(&archive_bytes)).unwrap();

    // 2. Build a project module with ONLY `main()`'s bytecode; FunctionId(1)
    //    is a 0-byte external stub linked by identity against `core.math::fn(0)`.
    let mut project = VbcModule::new("user.app".to_string());
    let main_name = project.intern_string("main");
    let ext_name = project.intern_string("core.math.add_twice");
    let m_start = project.bytecode.len();
    encode_instruction(&Instruction::LoadSmallI { dst: Reg(0), value: 10 }, &mut project.bytecode);
    encode_instruction(&Instruction::LoadSmallI { dst: Reg(1), value: 16 }, &mut project.bytecode);
    encode_instruction(
        &Instruction::Call {
            dst: Reg(2),
            func_id: 1,
            args: RegRange::new(Reg(0), 2),
        },
        &mut project.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut project.bytecode);
    let m_len = project.bytecode.len() - m_start;
    let main_id = project.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name: main_name,
        params: Default::default(),
        register_count: 4,
        bytecode_offset: m_start as u32,
        bytecode_length: m_len as u32,
        ..Default::default()
    });
    // Zero bytes copied into `project.bytecode` for the linked stdlib function!
    project.add_function(FunctionDescriptor {
        id: FunctionId(1),
        name: ext_name,
        params: vec![ParamDescriptor::default(), ParamDescriptor::default()].into(),
        register_count: 3,
        bytecode_offset: 0,
        bytecode_length: 0,
        ..Default::default()
    });

    // 3. Build, serialize, decode, verify, and attach the body-link table.
    let table = ArchiveBodyLinkTable::build(
        &archive_bytes,
        &archive,
        &[(FunctionId(1), "core.math", FunctionId(0))],
    )
    .unwrap();
    let decoded = ArchiveBodyLinkTable::from_bytes(&table.to_bytes()).unwrap();
    let resolved = Arc::new(decoded.verify_and_resolve(&archive_bytes, &archive).unwrap());

    let mut vm = Interpreter::new(Arc::new(project.clone()));
    // Without attached links, the 0-byte stub returns Unit (never fabricates 42).
    assert!(vm.execute_function(main_id).unwrap().is_unit());

    // With verified archive links attached, `main()` executes the immutable archive
    // body directly and returns (10 + 16) + 16 = 42.
    vm.reset();
    vm.state.attach_linked_bodies(Arc::clone(&resolved));
    assert_eq!(vm.execute_function(main_id).unwrap().try_as_i64(), Some(42));

    // Negative control: if the project stub's register_count disagrees with the
    // verified archive body, execution fails closed with InvalidBytecode!
    let mut bad_project = project;
    bad_project.functions[1].register_count = 99;
    let mut bad_vm = Interpreter::new(Arc::new(bad_project));
    bad_vm.state.attach_linked_bodies(resolved);
    assert!(matches!(
        bad_vm.execute_function(main_id),
        Err(InterpreterError::InvalidBytecode { .. })
    ));
}

#[test]
fn compact_module_reports_exact_byte_ownership_across_0_2_and_many_imports_and_rejects_init_cycles() {
    use std::sync::Arc;
    use verum_common::List;
    use verum_vbc::{
        RegRange,
        archive::validate_initialization_acyclic,
        instruction::BinaryIntOp,
        interpreter::Interpreter,
    };

    // Build a multi-member immutable stdlib archive with 16 distinct leaf functions.
    let mut stdlib_mod = VbcModule::new("core.arith".to_string());
    let mut stdlib_bodies: Vec<(Vec<u8>, u16, u16)> = Vec::new();
    for k in 0..16i8 {
        let name = stdlib_mod.intern_string(&format!("core.arith.add_{k}"));
        let start = stdlib_mod.bytecode.len();
        encode_instruction(&Instruction::LoadSmallI { dst: Reg(1), value: k + 1 }, &mut stdlib_mod.bytecode);
        encode_instruction(
            &Instruction::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            &mut stdlib_mod.bytecode,
        );
        encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut stdlib_mod.bytecode);
        let end = stdlib_mod.bytecode.len();
        stdlib_bodies.push((stdlib_mod.bytecode[start..end].to_vec(), 3, 1));
        stdlib_mod.add_function(FunctionDescriptor {
            id: FunctionId(k as u32),
            name,
            params: vec![ParamDescriptor::default()].into(),
            register_count: 3,
            bytecode_offset: start as u32,
            bytecode_length: (end - start) as u32,
            ..Default::default()
        });
    }
    let mut builder = ArchiveBuilder::stdlib();
    builder.add_module("core.arith", &stdlib_mod, &[]).unwrap();
    let archive_obj = builder.finish();
    let mut archive_bytes = Vec::new();
    write_archive(&archive_obj, &mut archive_bytes).unwrap();
    let archive = read_archive(std::io::Cursor::new(&archive_bytes)).unwrap();

    // Test 3 project scales: 0 imports, 2 imports, 16 imports.
    for imported_count in [0usize, 2, 16] {
        let mut proj = VbcModule::new(format!("proj_{imported_count}"));
        // fn main() -> Int: returns 100 (or calls last imported fn(100))
        let main_name = proj.intern_string("main");
        let m_start = proj.bytecode.len();
        encode_instruction(&Instruction::LoadSmallI { dst: Reg(0), value: 100 }, &mut proj.bytecode);
        if imported_count > 0 {
            encode_instruction(
                &Instruction::Call {
                    dst: Reg(1),
                    func_id: imported_count as u32,
                    args: RegRange::new(Reg(0), 1),
                },
                &mut proj.bytecode,
            );
            encode_instruction(&Instruction::Ret { value: Reg(1) }, &mut proj.bytecode);
        } else {
            encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut proj.bytecode);
        }
        let m_len = proj.bytecode.len() - m_start;
        proj.add_function(FunctionDescriptor {
            id: FunctionId(0),
            name: main_name,
            params: Default::default(),
            register_count: 2,
            bytecode_offset: m_start as u32,
            bytecode_length: m_len as u32,
            ..Default::default()
        });

        let mut expected_linked_bytes = 0usize;
        for i in 0..imported_count {
            let (body, regs, _) = &stdlib_bodies[i];
            let name = proj.intern_string(&format!("core.arith.add_{i}"));
            let off = proj.bytecode.len() as u32;
            proj.bytecode.extend_from_slice(body);
            expected_linked_bytes += body.len();
            proj.add_function(FunctionDescriptor {
                id: FunctionId((i + 1) as u32),
                name,
                params: vec![ParamDescriptor::default()].into(),
                register_count: *regs,
                bytecode_offset: off,
                bytecode_length: body.len() as u32,
                ..Default::default()
            });
        }

        proj.typed_facts = TypedExecutionFacts::derive_for_module(&proj);
        assert_eq!(proj.typed_facts.len(), imported_count + 1);
        assert!(proj.typed_facts.get(FunctionId(0)).unwrap().pure_no_alloc);
        let before_total = proj.bytecode.len();
        let (table, report) =
            ArchiveBodyLinkTable::compact_module(&mut proj, &archive_bytes, &archive).unwrap();

        assert_eq!(report.before_bytes, before_total);
        assert_eq!(report.linked_functions, imported_count);
        assert_eq!(report.local_functions, 1);
        assert_eq!(report.linked_bytes, expected_linked_bytes);
        assert_eq!(report.local_bytes, m_len);
        assert_eq!(report.after_bytes, m_len);
        assert_eq!(proj.bytecode.len(), m_len);
        proj.typed_facts.verify_against(&proj).unwrap();
        assert_eq!(proj.typed_facts, TypedExecutionFacts::derive_for_module(&proj));
        assert_eq!(proj.typed_facts.len(), 1);
        let caller = proj.typed_facts.get(FunctionId(0)).unwrap();
        assert_eq!(caller.pure_no_alloc, imported_count == 0);
        assert_eq!(caller.may_throw, imported_count != 0);

        // Wire round-trip (offline cache reload) + live execution parity
        let wire = table.to_bytes();
        let reloaded = ArchiveBodyLinkTable::from_bytes(&wire).unwrap();
        let resolved = Arc::new(reloaded.verify_and_resolve(&archive_bytes, &archive).unwrap());
        let mut vm = Interpreter::new(Arc::new(proj));
        vm.state.attach_linked_bodies(resolved);
        let expected_ret = if imported_count == 0 { 100 } else { 100 + imported_count as i64 };
        assert_eq!(vm.execute_function(FunctionId(0)).unwrap().try_as_i64(), Some(expected_ret));
    }

    // Initialization cycle detection: acyclic DAG passes; 3-node cycle fails closed!
    let acyclic = vec![
        (FunctionId(1), List::from(vec![FunctionId(2)])),
        (FunctionId(2), List::from(vec![FunctionId(3)])),
        (FunctionId(3), List::new()),
    ];
    assert!(validate_initialization_acyclic(&acyclic).is_ok());

    let cyclic = vec![
        (FunctionId(1), List::from(vec![FunctionId(2)])),
        (FunctionId(2), List::from(vec![FunctionId(3)])),
        (FunctionId(3), List::from(vec![FunctionId(1)])),
    ];
    assert!(matches!(
        validate_initialization_acyclic(&cyclic),
        Err(BodyLinkError::InitializationCycle(FunctionId(1)))
    ));
}

#[test]
fn replacing_links_on_identical_module_and_replacing_project_invalidates_all_caches() {
    use std::sync::Arc;
    use verum_vbc::interpreter::Interpreter;

    // Build two distinct archives returning 111 vs 222 for the same stub FunctionId(0).
    let make_archive = |ret_val: i64| {
        let mut m = VbcModule::new("core.const_ret".to_string());
        let name = m.intern_string("core.const_ret.val");
        let start = m.bytecode.len();
        encode_instruction(&Instruction::LoadI { dst: Reg(0), value: ret_val }, &mut m.bytecode);
        encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut m.bytecode);
        let len = m.bytecode.len() - start;
        m.add_function(FunctionDescriptor {
            id: FunctionId(0),
            name,
            params: Default::default(),
            register_count: 1,
            bytecode_offset: start as u32,
            bytecode_length: len as u32,
            ..Default::default()
        });
        let mut builder = ArchiveBuilder::stdlib();
        builder.add_module("core.const_ret", &m, &[]).unwrap();
        let a = builder.finish();
        let mut bytes = Vec::new();
        write_archive(&a, &mut bytes).unwrap();
        let parsed = read_archive(&mut Cursor::new(&bytes)).unwrap();
        let tbl = ArchiveBodyLinkTable::build(
            &bytes,
            &parsed,
            &[(FunctionId(0), "core.const_ret", FunctionId(0))],
        )
        .unwrap();
        Arc::new(tbl.verify_and_resolve(&bytes, &parsed).unwrap())
    };

    let links_a = make_archive(111);
    let links_b = make_archive(222);

    // Project 1: 0-byte stub at FunctionId(0), executed through the SAME Arc<VbcModule> + pc=0.
    let mut proj1 = VbcModule::new("proj1".to_string());
    let stub_name = proj1.intern_string("proj1.entry");
    proj1.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name: stub_name,
        params: Default::default(),
        register_count: 1,
        bytecode_offset: 0,
        bytecode_length: 0,
        ..Default::default()
    });
    let proj1_arc = Arc::new(proj1);

    // A different allocation with the same stub shape is a different
    // project image. Neither reset ordering may import A's verified body.
    let next = Arc::new((*proj1_arc).clone());
    for swap_before_reset in [true, false] {
        let mut probe = Interpreter::new(Arc::clone(&proj1_arc));
        probe.state.attach_linked_bodies(Arc::clone(&links_a));
        assert_eq!(probe.execute_function(FunctionId(0)).unwrap().try_as_i64(), Some(111));
        probe.reset();
        assert!(probe.state.linked_bodies().is_some());
        assert_eq!(probe.execute_function(FunctionId(0)).unwrap().try_as_i64(), Some(111));
        if swap_before_reset {
            probe.state.module = Arc::clone(&next);
            probe.reset();
        } else {
            probe.reset();
            probe.state.module = Arc::clone(&next);
        }
        let unlinked = probe.execute_function(FunctionId(0)).unwrap();
        assert!(unlinked.is_unit(), "stale body after swap_before_reset={swap_before_reset}");
        assert!(probe.state.linked_bodies().is_none());
        probe.state.attach_linked_bodies(Arc::clone(&links_b));
        assert_eq!(probe.execute_function(FunctionId(0)).unwrap().try_as_i64(), Some(222));
    }

    let mut vm = Interpreter::new(Arc::clone(&proj1_arc));
    vm.state.attach_linked_bodies(links_a);
    assert_eq!(vm.execute_function(FunctionId(0)).unwrap().try_as_i64(), Some(111));

    // Swap in link set B on the EXACT same Arc<VbcModule> and FunctionId(0) / pc=0.
    vm.reset();
    vm.state.attach_linked_bodies(links_b);
    assert_eq!(vm.execute_function(FunctionId(0)).unwrap().try_as_i64(), Some(222));

    // Replace the VM's project image with Project 2 (own body returning 333).
    // `replace_image` must evict Project 1's links so old links cannot serve Project 2.
    let mut proj2 = VbcModule::new("proj2".to_string());
    let p2_name = proj2.intern_string("proj2.entry");
    let start = proj2.bytecode.len();
    encode_instruction(&Instruction::LoadI { dst: Reg(0), value: 333 }, &mut proj2.bytecode);
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut proj2.bytecode);
    let len = proj2.bytecode.len() - start;
    proj2.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name: p2_name,
        params: Default::default(),
        register_count: 1,
        bytecode_offset: start as u32,
        bytecode_length: len as u32,
        ..Default::default()
    });
    vm.reset();
    vm.state.module = Arc::new(proj2);
    assert_eq!(vm.execute_function(FunctionId(0)).unwrap().try_as_i64(), Some(333));
    assert!(
        vm.state.linked_bodies().is_none(),
        "replace_image must evict stale archive links from prior project"
    );
}

#[test]
fn relocated_archive_body_links_compact_round_trip_execute_and_reject_tampering() {
    use std::sync::Arc;
    use verum_vbc::{
        RegRange,
        archive::RelocationPool,
        bytecode::encode_instructions_with_fixup,
        instruction::{BinaryIntOp, CompareOp},
        interpreter::Interpreter,
        module::{ConstId, Constant},
    };

    // 1. Build stdlib archive `core.calc` with TWO functions:
    //    - fn(0) `core.calc.bump(x) = x + ConstId(0)` (ConstId(0) = 7)
    //    - fn(1) `core.calc.dispatch(x)`: if x > 0 -> bump(x) + 10, else -> 99
    //      (contains conditional jump + Call to fn(0) + ConstId(1)=10)
    let mut stdlib = VbcModule::new("core.calc".to_string());
    let bump_name = stdlib.intern_string("core.calc.bump");
    let disp_name = stdlib.intern_string("core.calc.dispatch");
    let c0 = stdlib.add_constant(Constant::Int(7));
    let c1 = stdlib.add_constant(Constant::Int(10));

    let bump_start = stdlib.bytecode.len();
    encode_instructions_with_fixup(
        &[
            Instruction::LoadK { dst: Reg(1), const_id: c0.0 },
            Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(0), b: Reg(1) },
            Instruction::Ret { value: Reg(2) },
        ],
        &mut stdlib.bytecode,
    );
    let bump_len = stdlib.bytecode.len() - bump_start;
    stdlib.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name: bump_name,
        params: vec![ParamDescriptor::default()].into(),
        register_count: 3,
        bytecode_offset: bump_start as u32,
        bytecode_length: bump_len as u32,
        ..Default::default()
    });

    let disp_start = stdlib.bytecode.len();
    encode_instructions_with_fixup(
        &[
            Instruction::LoadSmallI { dst: Reg(1), value: 0 },
            Instruction::CmpI { op: CompareOp::Gt, dst: Reg(2), a: Reg(0), b: Reg(1) },
            Instruction::JmpNot { cond: Reg(2), offset: 5 }, // -> LoadSmallI 99
            Instruction::Call { dst: Reg(3), func_id: 0, args: RegRange::new(Reg(0), 1) },
            Instruction::LoadK { dst: Reg(4), const_id: c1.0 },
            Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(3), a: Reg(3), b: Reg(4) },
            Instruction::Ret { value: Reg(3) },
            Instruction::LoadSmallI { dst: Reg(3), value: 99 },
            Instruction::Ret { value: Reg(3) },
        ],
        &mut stdlib.bytecode,
    );
    let disp_len = stdlib.bytecode.len() - disp_start;
    stdlib.add_function(FunctionDescriptor {
        id: FunctionId(1),
        name: disp_name,
        params: vec![ParamDescriptor::default()].into(),
        register_count: 5,
        bytecode_offset: disp_start as u32,
        bytecode_length: disp_len as u32,
        ..Default::default()
    });

    let mut builder = ArchiveBuilder::stdlib();
    builder.add_module("core.calc", &stdlib, &[]).unwrap();
    let archive_obj = builder.finish();
    let mut archive_bytes = Vec::new();
    write_archive(&archive_obj, &mut archive_bytes).unwrap();
    let archive = read_archive(&mut Cursor::new(&archive_bytes)).unwrap();

    // 2. Build project module where stdlib IDs are heavily relocated into multi-byte varints:
    //    - ConstId(0)->ConstId(300), ConstId(1)->ConstId(301) (widens LoadK!)
    //    - FunctionId(0)->FunctionId(500), FunctionId(1)->FunctionId(501) (widens Call + shifts JmpNot!)
    let mut proj = VbcModule::new("user.reloc".to_string());
    for i in 0..300i64 {
        proj.add_constant(Constant::Int(i));
    }
    let pc0 = proj.add_constant(Constant::Int(7));
    let pc1 = proj.add_constant(Constant::Int(10));
    assert_eq!(pc0, ConstId(300));
    assert_eq!(pc1, ConstId(301));

    // fn(0): main() = dispatch(25) + dispatch(-1) = ((25+7)+10) + 99 = 141
    let main_name = proj.intern_string("main");
    let m_start = proj.bytecode.len();
    encode_instructions_with_fixup(
        &[
            Instruction::LoadSmallI { dst: Reg(0), value: 25 },
            Instruction::Call { dst: Reg(1), func_id: 501, args: RegRange::new(Reg(0), 1) },
            Instruction::LoadSmallI { dst: Reg(2), value: -1 },
            Instruction::Call { dst: Reg(3), func_id: 501, args: RegRange::new(Reg(2), 1) },
            Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(1), b: Reg(3) },
            Instruction::Ret { value: Reg(4) },
        ],
        &mut proj.bytecode,
    );
    let m_len = proj.bytecode.len() - m_start;
    proj.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name: main_name,
        params: Default::default(),
        register_count: 5,
        bytecode_offset: m_start as u32,
        bytecode_length: m_len as u32,
        ..Default::default()
    });
    // Padding empty stubs 1..500 so relocated stdlib functions sit at 500 and 501.
    for pad in 1..500u32 {
        let pname = proj.intern_string(&format!("pad_{pad}"));
        proj.add_function(FunctionDescriptor {
            id: FunctionId(pad),
            name: pname,
            ..Default::default()
        });
    }

    let p_bump_name = proj.intern_string("core.calc.bump");
    let pb_start = proj.bytecode.len();
    encode_instructions_with_fixup(
        &[
            Instruction::LoadK { dst: Reg(1), const_id: pc0.0 },
            Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(0), b: Reg(1) },
            Instruction::Ret { value: Reg(2) },
        ],
        &mut proj.bytecode,
    );
    let pb_len = proj.bytecode.len() - pb_start;
    proj.add_function(FunctionDescriptor {
        id: FunctionId(500),
        name: p_bump_name,
        params: vec![ParamDescriptor::default()].into(),
        register_count: 3,
        bytecode_offset: pb_start as u32,
        bytecode_length: pb_len as u32,
        ..Default::default()
    });

    let p_disp_name = proj.intern_string("core.calc.dispatch");
    let pd_start = proj.bytecode.len();
    encode_instructions_with_fixup(
        &[
            Instruction::LoadSmallI { dst: Reg(1), value: 0 },
            Instruction::CmpI { op: CompareOp::Gt, dst: Reg(2), a: Reg(0), b: Reg(1) },
            Instruction::JmpNot { cond: Reg(2), offset: 5 },
            Instruction::Call { dst: Reg(3), func_id: 500, args: RegRange::new(Reg(0), 1) },
            Instruction::LoadK { dst: Reg(4), const_id: pc1.0 },
            Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(3), a: Reg(3), b: Reg(4) },
            Instruction::Ret { value: Reg(3) },
            Instruction::LoadSmallI { dst: Reg(3), value: 99 },
            Instruction::Ret { value: Reg(3) },
        ],
        &mut proj.bytecode,
    );
    let pd_len = proj.bytecode.len() - pd_start;
    assert_ne!(pd_len, disp_len, "varint widening must grow relocated dispatch body");
    proj.add_function(FunctionDescriptor {
        id: FunctionId(501),
        name: p_disp_name,
        params: vec![ParamDescriptor::default()].into(),
        register_count: 5,
        bytecode_offset: pd_start as u32,
        bytecode_length: pd_len as u32,
        ..Default::default()
    });

    // 3. Direct-only compaction links 0 functions (both bodies were relocated),
    //    while `compact_module_relocated` links BOTH bodies and strips 100% of stdlib bytecode!
    proj.typed_facts = TypedExecutionFacts::derive_for_module(&proj);
    assert_eq!(proj.typed_facts.len(), 3);
    let mut direct_copy = proj.clone();
    let (_, direct_report) =
        ArchiveBodyLinkTable::compact_module(&mut direct_copy, &archive_bytes, &archive).unwrap();
    assert_eq!(direct_report.linked_functions, 0);
    assert_eq!(direct_copy.typed_facts, proj.typed_facts);

    let (table, report) =
        ArchiveBodyLinkTable::compact_module_relocated(&mut proj, &archive_bytes, &archive)
            .unwrap();
    assert_eq!(report.identical_functions, 0);
    assert_eq!(report.relocated_functions, 2);
    assert_eq!(report.linked_functions, 2);
    assert_eq!(report.after_bytes, m_len);
    assert_eq!(proj.bytecode.len(), m_len);
    assert_eq!(table.relocation_plans.len(), 1);
    proj.typed_facts.verify_against(&proj).unwrap();
    assert_eq!(proj.typed_facts.len(), 1);
    let caller = proj.typed_facts.get(FunctionId(0)).unwrap();
    assert!(!caller.pure_no_alloc && caller.may_throw);
    assert_eq!(proj.typed_facts, TypedExecutionFacts::derive_for_module(&proj));

    // A second pass sees only the remaining local bodies. It must not
    // infer stronger guarantees for calls through the external table.
    let first_facts = proj.typed_facts.clone();
    let (_, repeated) =
        ArchiveBodyLinkTable::compact_module_relocated(&mut proj, &archive_bytes, &archive)
            .unwrap();
    assert_eq!(repeated.linked_functions, 0);
    assert_eq!(proj.typed_facts, first_facts);
    proj.typed_facts.verify_against(&proj).unwrap();

    // The first pass owns the original external bindings.
    // 4. VBLN v2 wire round-trip + offline resolve + live VM execution parity!
    let wire = table.to_bytes();
    let decoded = ArchiveBodyLinkTable::from_bytes(&wire).unwrap();
    assert_eq!(decoded, table);
    let resolved = Arc::new(decoded.verify_and_resolve(&archive_bytes, &archive).unwrap());
    let mut vm = Interpreter::new(Arc::new(proj));
    vm.state.attach_linked_bodies(resolved);
    assert_eq!(vm.execute_function(FunctionId(0)).unwrap().try_as_i64(), Some(141));

    // 5. Negative controls (all fail closed!):
    // a) Tampered relocation binding -> post-relocation digest mismatch
    let mut tampered_plan = table.clone();
    tampered_plan.relocation_plans[0].bindings[0].2 += 1;
    assert!(matches!(
        tampered_plan.verify_and_resolve(&archive_bytes, &archive),
        Err(BodyLinkError::BodyIdentityMismatch { .. })
    ));

    // b) Duplicate (pool, src) key in relocation plan -> MalformedTable
    let mut dup_binding = table.clone();
    let first_b = dup_binding.relocation_plans[0].bindings[0];
    dup_binding.relocation_plans[0].bindings.push(first_b);
    assert!(matches!(
        dup_binding.verify_and_resolve(&archive_bytes, &archive),
        Err(BodyLinkError::MalformedTable(_))
    ));

    // c) Out-of-range relocation_plan_index -> MalformedTable
    let mut oob_plan = table.clone();
    oob_plan.entries[0].relocation_plan_index = Some(99);
    assert!(matches!(
        oob_plan.verify_and_resolve(&archive_bytes, &archive),
        Err(BodyLinkError::MalformedTable(_))
    ));

    // d) Tampered archive_body_digest -> BodyIdentityMismatch
    let mut bad_raw = table.clone();
    bad_raw.entries[0].archive_body_digest[0] ^= 0xAA;
    assert!(matches!(
        bad_raw.verify_and_resolve(&archive_bytes, &archive),
        Err(BodyLinkError::BodyIdentityMismatch { .. })
    ));

    // e) Invalid pool tag on wire -> MalformedTable
    assert!(RelocationPool::from_byte(5).is_none());
}

#[test]
fn compact_rejects_stale_vbtf_before_touching_a_linked_body() {
    let (bytes, archive) = make_archive_bytes(42, 99);
    for relocated in [false, true] {
        let mut project = build_test_module("core.alpha", 42);
        let facts = TypedExecutionFacts::derive_for_module(&project);
        let mut bad = facts.get(FunctionId(0)).unwrap().clone();
        bad.bytecode_digest[0] ^= 1;
        project.typed_facts.insert(bad).unwrap();
        let before = project.bytecode.clone();
        let result = if relocated {
            ArchiveBodyLinkTable::compact_module_relocated(&mut project, &bytes, &archive)
        } else {
            ArchiveBodyLinkTable::compact_module(&mut project, &bytes, &archive)
        };
        assert!(matches!(result, Err(BodyLinkError::MalformedTable(_))));
        assert_eq!(project.bytecode, before);
        assert_eq!(project.functions[0].bytecode_length as usize, before.len());
        assert!(project.typed_facts.verify_against(&project).is_err());
    }
}

#[test]
fn compact_preserves_only_previously_supplied_local_vbtf_guarantees() {
    use verum_vbc::VbcFlags;

    let (bytes, archive) = make_archive_bytes(42, 99);
    let mut source = build_test_module("core.alpha", 42);
    let other = build_test_module("local", 41);
    let mut local = other.functions[0].clone();
    local.id = FunctionId(1);
    local.name = source.intern_string("local.answer");
    local.bytecode_offset = source.bytecode.len() as u32;
    source.bytecode.extend_from_slice(&other.bytecode);
    source.add_function(local);
    let initial = TypedExecutionFacts::derive_for_module(&source);
    assert_eq!(initial.len(), 2);
    for include_local in [false, true] {
        let mut project = source.clone();
        project.header.flags.insert(VbcFlags::HAS_TYPED_FACTS);
        let mut prior = initial.get(FunctionId(1)).unwrap().clone();
        prior.pure_no_alloc = false;
        prior.may_throw = true;
        if include_local {
            project.typed_facts.insert(prior.clone()).unwrap();
        } else {
            project.typed_facts.insert(initial.get(FunctionId(0)).unwrap().clone()).unwrap();
        }
        let (_, report) =
            ArchiveBodyLinkTable::compact_module(&mut project, &bytes, &archive).unwrap();
        assert_eq!(report.linked_functions, 1);
        assert_eq!(project.functions[1].bytecode_offset, 0);
        assert!(project.typed_facts.get(FunctionId(0)).is_none());
        assert_eq!(project.typed_facts.get(FunctionId(1)), include_local.then_some(&prior));
        assert_eq!(project.header.flags.contains(VbcFlags::HAS_TYPED_FACTS), include_local);
        project.typed_facts.verify_against(&project).unwrap();
    }
}
