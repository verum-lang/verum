//! A linked consumer that has lost the source allocator's private site.
//! Exercise the pass over the sparse-to-final ID map, not just the matcher.
use super::{
    CursorSites, FunctionId, Instruction as I, Reg, TypeId, VbcCodegen, VbcModule, compile_walk,
};
use crate::instruction::RegRange;

fn consumer() -> (VbcCodegen, VbcModule, usize) {
    let (mut cg, mut module) = compile_walk(false);
    let index = module.find_function_by_name("caller.issued").unwrap().0 as usize;
    let id = cg.functions[index].descriptor.id;
    let site = &cg.cursor_sites[&id].sites[0];
    let caller = &mut module.functions[index];
    let body = caller.instructions.as_deref().unwrap();
    let make = cg
        .functions
        .iter()
        .position(|f| Some(f.descriptor.id) == site.factory)
        .unwrap() as u32;
    let I::Call {
        func_id: convert, ..
    } = body[site.entry - 2]
    else {
        panic!("conversion")
    };
    let I::CallM { method_id, .. } = body[site.entry + 2] else {
        panic!("step")
    };
    let cursor = site.cursor.clone();
    let root = Reg(3);
    let stage = Reg(4);
    let owner = Reg(5);
    let code = vec![
        I::Nop,
        I::LoadI {
            dst: Reg(1),
            value: 0,
        },
        I::LoadI {
            dst: Reg(2),
            value: 3,
        },
        I::Call {
            dst: root,
            func_id: make,
            args: RegRange {
                start: Reg(1),
                count: 2,
            },
        },
        I::Mov {
            dst: stage,
            src: root,
        },
        I::Call {
            dst: root,
            func_id: convert,
            args: RegRange {
                start: stage,
                count: 1,
            },
        },
        I::Mov {
            dst: owner,
            src: root,
        },
        I::TryBegin { handler_offset: 11 },
        I::BindMethodReceiver {
            type_ref: cursor.clone(),
        },
        I::CallM {
            dst: root,
            receiver: owner,
            method_id,
            args: RegRange::default(),
        },
        I::IsVar {
            dst: Reg(6),
            value: root,
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(6),
            offset: 4,
        },
        I::GetVariantData {
            dst: Reg(7),
            variant: root,
            field: 0,
        },
        I::Nop,
        I::Jmp { offset: -6 },
        I::DropRef { src: owner },
        I::TryEnd,
        I::Jmp { offset: 3 },
        I::DropTyped {
            src: owner,
            type_ref: cursor,
        },
        I::RethrowException,
        I::Nop,
        I::LoadI {
            dst: owner,
            value: 42,
        },
        I::Ret { value: owner },
    ];
    caller.register_count = 8;
    caller.value_uses = None;
    caller.instructions = Some(code.clone());
    let mut original = code;
    for op in &mut original {
        if let I::Call { func_id, .. } = op {
            *func_id = cg.functions[*func_id as usize].descriptor.id.0;
        }
    }
    let candidate = CursorSites::imported(&original).unwrap();
    cg.functions[index].instructions = original;
    cg.cursor_sites.insert(id, candidate);
    (cg, module, index)
}

fn apply(cg: &VbcCodegen, module: &mut VbcModule) {
    cg.lower_imported_cursors(module, |id| {
        cg.functions
            .iter()
            .position(|f| f.descriptor.id == id)
            .map(|i| FunctionId(i as u32))
    });
}

#[test]
fn imported_cursor_retires_only_the_transferred_shell_and_preserves_edges() {
    let (cg, mut image, index) = consumer();
    apply(&cg, &mut image);
    let code = image.functions[index].instructions.as_deref().unwrap();
    assert!(matches!(code[4], I::LoadUnit { dst: Reg(4) }));
    assert!(matches!(code[5], I::Call { dst: Reg(3), args, .. } if args.start == Reg(3)));
    assert!(matches!(code[15], I::DropTyped { src: Reg(5), .. }));
    assert_eq!(code[15], code[18]);
    let mut wire = Default::default();
    crate::bytecode::encode_instructions_with_fixup(code, &mut wire);
    assert_eq!(crate::bytecode::decode_relocatable(&wire).unwrap(), code);
}

#[test]
fn wire_only_archive_recovers_ownership_at_final_link() {
    check_wire_archive(false);
}

#[test]
fn wire_only_archive_borrows_the_alias_before_the_next_step() {
    check_wire_archive(true);
}

fn check_wire_archive(observe: bool) {
    use crate::bytecode::{decode_relocatable, encode_instructions_with_fixup};
    use verum_common::Map;
    let (_, mut archive, index) = consumer();
    // The archive owns a single bytecode view. No private allocator or
    // CursorSites object survives crossing this boundary.
    let caller = &mut archive.functions[index];
    let mut code = caller.instructions.take().unwrap();
    // Borrow the projected slot in both views. The only mutation replaces
    // the projection with the owner. A general observer would disqualify
    // even the valid view, since it can read the entire register window.
    let alias_pc = if observe {
        code[13] = I::RefLocal {
            dst: Reg(6),
            src: Reg(7),
        };
        12
    } else {
        13
    };
    let start = archive.bytecode.len();
    caller.bytecode_offset = start as u32;
    caller.bytecode_length = encode_instructions_with_fixup(&code, &mut archive.bytecode) as u32;
    for f in &mut archive.functions {
        f.instructions = None;
    }
    let mut client = VbcCodegen::new();
    client.import_archive_module_types(&archive);
    let ids: Map<_, _> = archive
        .functions
        .iter()
        .map(|f| (f.id.0, FunctionId(4000 + f.id.0)))
        .collect();
    let ids = ids.into();
    assert!(client.merge_archive_function_bodies(&archive, &ids) > 0);
    assert_eq!(client.merge_archive_function_bodies(&archive, &ids), 0);
    let module = client.finalize_module_from_state().unwrap();
    let id = module.find_function_by_name("caller.issued").unwrap();
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    let end = start + f.bytecode_length as usize;
    let linked = decode_relocatable(&module.bytecode[start..end]).unwrap();
    assert_eq!(linked.as_slice(), f.instructions.as_deref().unwrap());
    assert!(matches!(linked[4], I::LoadUnit { dst: Reg(4) }), "{linked:?}");
    assert!(matches!(linked[5], I::Call { dst: Reg(3), args, .. } if args.start == Reg(3)));
    assert!(matches!(linked[15], I::DropTyped { src: Reg(5), .. }));
    assert_eq!(linked[15], linked[18]);
    assert_eq!(&linked[12..15], &code[12..15]);
    assert_eq!(
        module.bytecode,
        client.finalize_module_from_state().unwrap().bytecode
    );
    assert!(matches!(code[15], I::DropRef { src: Reg(5) }));

    // Same declaration and ID map, but the actual bytes publish an alias.
    // A stale, admissible decoded view must never authorize the rewrite.
    let mut aliased = code.clone();
    aliased[alias_pc] = I::Mov {
        dst: Reg(7),
        src: Reg(5),
    };
    let caller = &mut archive.functions[index];
    caller.instructions = Some(code);
    caller.bytecode_offset = archive.bytecode.len() as u32;
    caller.bytecode_length = encode_instructions_with_fixup(&aliased, &mut archive.bytecode) as u32;
    let mut next = VbcCodegen::new();
    next.import_archive_module_types(&archive);
    assert!(next.merge_archive_function_bodies(&archive, &ids) > 0);
    let image = next.finalize_module_from_state().unwrap();
    let id = image.find_function_by_name("caller.issued").unwrap();
    let f = image.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    let end = start + f.bytecode_length as usize;
    let rejected = decode_relocatable(&image.bytecode[start..end]).unwrap();
    // The rejected handoff still goes through ordinary move coalescing.
    // The factory writes directly to R4, eliminating the staging Mov at 4.
    // Conversion must consume R4, never the private R3 used on acceptance.
    assert_eq!(f.instructions.as_deref(), Some(rejected.as_slice()));
    assert_eq!(rejected.len() + 1, aliased.len());
    let I::Call {
        func_id: factory,
        args,
        ..
    } = linked[3]
    else {
        panic!("factory")
    };
    let I::Call {
        func_id: convert, ..
    } = linked[5]
    else {
        panic!("conversion")
    };
    assert_eq!(
        rejected[3],
        I::Call {
            dst: Reg(4),
            func_id: factory,
            args
        }
    );
    assert_eq!(
        rejected[4],
        I::Call {
            dst: Reg(3),
            func_id: convert,
            args: RegRange {
                start: Reg(4),
                count: 1
            },
        }
    );
    assert_eq!(rejected[5], aliased[6]);
    assert_eq!(&rejected[11..15], &aliased[12..16]);
}

#[test]
fn imported_cursor_rejects_an_alias_an_extra_edge_or_a_stale_body() {
    let (mut cg, mut image, index) = consumer();
    let original = image.functions[index].instructions.clone().unwrap();
    for (pc, op) in [
        (
            0,
            I::RefLocal {
                dst: Reg(7),
                src: Reg(3),
            },
        ),
        (
            0,
            I::Ref {
                dst: Reg(7),
                src: Reg(4),
            },
        ),
        (
            0,
            I::RefLocal {
                dst: Reg(7),
                src: Reg(5),
            },
        ),
        (0, I::Jmp { offset: 5 }),
        (0, I::Jmp { offset: i32::MAX }),
        (0, I::Jmp { offset: i32::MIN }),
        (
            0,
            I::Guard {
                reg: Reg(7),
                expected_type: TypeId::INT.0,
                deopt_offset: 6,
            },
        ),
        (
            13,
            I::Mov {
                dst: Reg(7),
                src: Reg(5),
            },
        ),
        (
            13,
            I::Mov {
                dst: Reg(7),
                src: Reg(4),
            },
        ),
        (13, I::Jmp { offset: -4 }),
        (13, I::Jmp { offset: 3 }),
        (13, I::Jmp { offset: 5 }),
        (13, I::DropRef { src: Reg(5) }),
        (13, I::Ret { value: Reg(7) }),
        (
            18,
            I::Mov {
                dst: Reg(7),
                src: Reg(3),
            },
        ),
        (
            20,
            I::JmpIf {
                cond: Reg(7),
                offset: 2,
            },
        ),
        (
            21,
            I::Mov {
                dst: Reg(5),
                src: Reg(5),
            },
        ),
    ] {
        let mut changed = original.clone();
        changed[pc] = op;
        image.functions[index].instructions = Some(changed.clone());
        apply(&cg, &mut image);
        assert_eq!(image.functions[index].instructions.as_ref(), Some(&changed));
    }
    image.functions[index].instructions = Some(original.clone());
    image.functions[index].func_id_base = 1;
    apply(&cg, &mut image);
    assert_eq!(
        image.functions[index].instructions.as_ref(),
        Some(&original)
    );
    image.functions[index].func_id_base = 0;
    cg.functions[index].instructions[0] = I::LoadUnit { dst: Reg(7) };
    apply(&cg, &mut image);
    assert_eq!(
        image.functions[index].instructions.as_ref(),
        Some(&original)
    );
}
