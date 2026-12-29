//! Test the actual linked Iterator declaration, with and without decoded IR.
use super::compile_walk;
use crate::{
    bytecode::{decode_instruction, encode_instruction},
    deserialize::deserialize_module_validated,
    instruction::{Instruction as I, Reg},
    iteration_step::ownership::{FreshStep, inspect},
    module::{FunctionId, VbcModule},
    serialize::serialize_module,
    types::TypeId,
};
use verum_common::List;

#[derive(Clone, Copy)]
struct Site {
    caller: FunctionId,
    resume: u32,
    producer: FunctionId,
    make: u32,
    shape: (TypeId, u32, u32),
}
impl Site {
    fn check(self, m: &VbcModule) -> Option<FreshStep> {
        inspect(
            m,
            self.caller,
            self.resume,
            self.producer,
            self.make,
            self.shape,
        )
    }
}

fn body(m: &VbcModule, id: FunctionId) -> &[u8] {
    let f = m.get_function(id).unwrap();
    &m.bytecode[f.bytecode_offset as usize..][..f.bytecode_length as usize]
}

fn fixture() -> (VbcModule, List<Site>) {
    let (cg, m) = compile_walk(false);
    let caller = m.find_function_by_name("caller.walk").unwrap();
    let f = &cg.functions[caller.0 as usize];
    let step = cg.cursor_sites[&f.descriptor.id].sites[0].step;
    let producer = FunctionId(
        cg.functions
            .iter()
            .position(|f| f.descriptor.id == step)
            .unwrap() as u32,
    );
    let mut resume = 0;
    while !matches!(
        decode_instruction(body(&m, caller), &mut resume).unwrap(),
        I::CallM { .. }
    ) {}
    let mut sites = List::new();
    let mut pc = 0;
    let w = body(&m, producer);
    while pc < w.len() {
        if let I::MakeVariantTyped {
            type_id,
            tag,
            field_count,
            ..
        } = decode_instruction(w, &mut pc).unwrap()
        {
            sites.push(Site {
                caller,
                resume: resume as u32,
                producer,
                make: pc as u32,
                shape: (TypeId(type_id), tag, field_count),
            });
        }
    }
    assert!(sites.iter().any(|s| s.shape.2 == 1));
    assert!(sites.iter().any(|s| s.shape.2 == 0));
    (m, sites)
}

#[test]
fn linked_step_proves_fresh_shell_on_both_edges() {
    let (m, sites) = fixture();
    let wire = deserialize_module_validated(&serialize_module(&m).unwrap()).unwrap();
    for site in sites {
        let proof = site.check(&m).expect("linked producer and projection");
        assert_eq!(site.check(&wire), Some(proof));
        assert!(proof.none_target > proof.after_projection && proof.after_projection > site.resume);
    }
}

#[test]
fn ordinary_dispatch_reports_the_observed_empty_step() {
    let (m, sites) = fixture();
    let none = *sites.iter().find(|s| s.shape.2 == 0).unwrap();
    let expected = none.check(&m).unwrap();
    // A raw module has no admission to private-return optimizations.
    let mut vm = crate::interpreter::Interpreter::new(std::sync::Arc::new(m));
    for invocation in 1..=2 {
        let result = vm.execute_function(none.caller).unwrap();
        assert_eq!(result.try_as_i64(), Some(0));
        let report = vm.state.heap.census();
        assert!(report.complete);
        let mut observed = 0;
        for (event, n) in report.variant_declines {
            if event.origin.is_some_and(|o| {
                o.function_id == none.producer
                    && o.caller == Some(none.caller)
                    && o.return_pc == Some(none.resume)
            }) {
                assert_eq!(event.after_make, none.make);
                assert_eq!(event.fresh_step, Some(expected));
                observed += n;
            }
        }
        assert_eq!(observed, invocation);
    }

    // A replacement image can assign the same IDs and offsets. The
    // counters span both images but no producer proof may span them.
    vm.state.module = std::sync::Arc::new(fixture().0);
    assert_eq!(
        vm.execute_function(none.caller).unwrap().try_as_i64(),
        Some(0)
    );
    let report = vm.state.heap.census();
    assert!(report.complete);
    let mut observed = 0;
    for (event, n) in report.variant_declines {
        assert_eq!(event.fresh_step, None);
        if event.origin.is_some_and(|o| {
            o.function_id == none.producer
                && o.caller == Some(none.caller)
                && o.return_pc == Some(none.resume)
        }) {
            observed += n;
        }
    }
    assert_eq!(observed, 3);
}

#[test]
fn requires_an_actual_cursor_cleanup_on_the_empty_branch() {
    let (mut m, sites) = fixture();
    let site = sites[0];
    let proof = site.check(&m).unwrap();
    let target = m.get_function(site.caller).unwrap().bytecode_offset + proof.none_target;
    m.bytecode[target as usize] = crate::instruction::Opcode::Nop.to_byte();
    assert!(site.check(&m).is_none());
}

#[test]
fn projection_field_must_have_its_exact_encoding() {
    let (mut m, sites) = fixture();
    let site = sites[0];
    let proof = site.check(&m).unwrap();
    let f = m.get_function(site.caller).unwrap();
    let at = (f.bytecode_offset + proof.after_projection - 1) as usize;
    assert_eq!(m.bytecode[at], 0);
    // The same field index in two bytes consumes one more byte of the
    // original stream. The evidence must cover the exact projection.
    m.bytecode[at..at + 2].copy_from_slice(&[0x80, 0]);
    assert!(site.check(&m).is_none());
}

#[test]
fn rejects_stale_or_rebound_iteration_sites() {
    let (mut m, sites) = fixture();
    let site = sites[0];
    assert!(site.check(&m).is_some());
    assert!(
        Site {
            resume: site.resume + 1,
            ..site
        }
        .check(&m)
        .is_none()
    );
    assert!(
        Site {
            make: site.make + 1,
            ..site
        }
        .check(&m)
        .is_none()
    );
    let mut other = m.get_function(site.producer).unwrap().clone();
    other.id = FunctionId(m.functions.len() as u32);
    let producer = m.add_function(other);
    assert!(Site { producer, ..site }.check(&m).is_none());
    // Keep the original cached instructions but replace the actual projected result.
    let resume = m.get_function(site.caller).unwrap().bytecode_offset + site.resume;
    m.bytecode[resume as usize + 2] ^= 1;
    assert!(site.check(&m).is_none());
}

#[test]
fn rejects_aliased_or_uninitialized_step_results() {
    let (mut m, sites) = fixture();
    let site = sites[0];
    let dst = Reg(1);
    let init = I::MakeVariantTyped {
        dst,
        type_id: site.shape.0.0,
        tag: verum_common::well_known_types::maybe_success_tag(),
        field_count: 1,
    };
    let set = I::SetVariantData {
        variant: dst,
        field: 0,
        value: Reg(2),
    };
    let ret = I::Ret { value: dst };
    let mut test = |tail: &[I]| {
        let start = m.bytecode.len();
        encode_instruction(
            &I::LoadI {
                dst: Reg(2),
                value: 7,
            },
            &mut m.bytecode,
        );
        encode_instruction(&init, &mut m.bytecode);
        let make = (m.bytecode.len() - start) as u32;
        for op in tail {
            encode_instruction(op, &mut m.bytecode);
        }
        let f = &mut m.functions[site.producer.0 as usize];
        f.bytecode_offset = start as u32;
        f.bytecode_length = (m.bytecode.len() - start) as u32;
        Site {
            make,
            shape: (
                site.shape.0,
                verum_common::well_known_types::maybe_success_tag(),
                1,
            ),
            ..site
        }
        .check(&m)
    };
    assert!(test(&[set.clone(), ret.clone()]).is_some());
    assert!(test(std::slice::from_ref(&ret)).is_none());
    // A move may transfer the unique result. Reading the earlier alias is
    // forbidden even on a branch which this particular input never takes.
    let transfer = I::Mov {
        src: dst,
        dst: Reg(3),
    };
    let moved = I::Ret { value: Reg(3) };
    assert!(test(&[set.clone(), transfer.clone(), moved.clone()]).is_some());
    let jump_over = encode_instruction(&moved, &mut Default::default()) as i32;
    assert!(
        test(&[
            set.clone(),
            transfer,
            I::JmpIf {
                cond: Reg(2),
                offset: jump_over
            },
            moved,
            ret.clone()
        ])
        .is_none()
    );
    for escape in [
        I::Mov {
            src: dst,
            dst: Reg(3),
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: dst,
        },
        I::Ref {
            dst: Reg(3),
            src: dst,
        },
        set.clone(),
        I::Jmp { offset: -1 },
    ] {
        assert!(test(&[set.clone(), escape, ret.clone()]).is_none());
    }
}
