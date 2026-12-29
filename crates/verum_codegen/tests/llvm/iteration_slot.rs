//! T6652. Exercise the physical proof independently of body sealing. Each
//! mutation is parsed and LLVM-verified before constructing a fresh index.
use crate::llvm::native_call::iteration_step::iteration_slot::Flow;
use verum_llvm::{context::Context, memory_buffer::MemoryBuffer, values::InstructionOpcode as Op};

// Model both retirements, a nested switch, normal loop re-entry and a
// separate continuation of a call that can return twice.
const IR: &str = r#"
declare i32 @checkpoint() returns_twice
declare void @observe(ptr)
define void @probe(i1 %empty, i32 %choice, ptr %callback) {
entry:
  %slot = alloca i64, align 8
  %item = alloca i64, align 8
  %resume = call i32 @checkpoint()
  %caught = icmp ne i32 %resume, 0
  br i1 %caught, label %handler, label %step
handler:
  ret void
step:
  store i64 123, ptr %slot, align 8
  %tag = load i64, ptr %slot, align 8
  br i1 %empty, label %end, label %project
project:
  %data = load i64, ptr %slot, align 8
  store i64 %data, ptr %item, align 8
  switch i32 %choice, label %step [ i32 0, label %reuse
                                     i32 1, label %tail ]
tail:
  br label %end
reuse:
  store double 0.000000e+00, ptr %slot, align 8
  %fresh = load double, ptr %slot, align 8
  ret void
end:
  ret void
}
"#;

fn proof(ir: &str, reentries: usize, index_limit: usize, site_limit: usize) -> bool {
    let context = Context::create();
    let module = context
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(),
            "iteration-slot",
        ))
        .unwrap();
    module.verify().unwrap();
    let caller = module.get_function("probe").unwrap();
    let blocks = caller.get_basic_blocks();
    let block = |label: &str| {
        blocks
            .iter()
            .copied()
            .find(|b| b.get_name().to_bytes() == label.as_bytes())
            .unwrap()
    };
    let cell = block("entry").get_first_instruction().unwrap();
    let branch = block("step").get_terminator().unwrap();
    let transfer = block("project")
        .get_instructions()
        .find(|op| op.get_opcode() == Op::Store)
        .unwrap();
    let mut index_budget = index_limit;
    let Some(flow) = Flow::index(&blocks, reentries, &mut index_budget) else {
        return false;
    };
    let mut site_budget = site_limit;
    flow.unread(cell, branch, transfer, &mut site_budget)
        .is_some()
}

fn accepted(ir: &str) -> bool {
    proof(ir, 1, 50_000, 50_000)
}

#[test]
fn full_overwrites_cut_loops_and_roots_are_checked_separately() {
    assert!(accepted(IR));
    assert!(accepted(
        &IR.replace("%slot = alloca i64", "%slot = alloca double")
    ));
    assert!(accepted(&IR.replace("br label %end", "br label %tail")));
    let reenter = IR.replace("br label %end", "br label %project");
    assert!(
        !accepted(&reenter),
        "a back edge must inspect the prefix of project"
    );
    let killed = IR.replace(
        "br label %end",
        "store i64 0, ptr %slot, align 8\n  br label %project",
    );
    assert!(accepted(&killed));
}

#[test]
fn either_exit_a_switch_arm_or_a_nonlocal_return_can_expose_the_word() {
    for prefix in [
        "handler:",
        "end:",
        "tail:",
        "reuse:",
        "step:",
        "store i64 %data, ptr %item, align 8",
    ] {
        let mutated = IR.replace(
            prefix,
            &format!("{prefix}\n  %old = load i64, ptr %slot, align 8"),
        );
        assert!(!accepted(&mutated), "missed read after {prefix}");
    }
    let repeated = IR.replace(
        "handler:",
        "handler:\n  store i64 0, ptr %slot, align 8\n  %new = load i64, ptr %slot, align 8",
    );
    assert!(accepted(&repeated));
}

#[test]
fn addresses_atomic_or_partial_accesses_and_opaque_flow_cannot_certify_a_cell() {
    for op in [
        "call void @observe(ptr %slot)",
        "call void %callback()",
        "store ptr %slot, ptr %item, align 8",
        "%address = ptrtoint ptr %slot to i64",
        "%derived = getelementptr i8, ptr %slot, i64 0",
        "store i32 0, ptr %slot, align 4",
        "store i128 0, ptr %slot, align 8",
        "store volatile i64 0, ptr %slot, align 8",
        "store atomic i64 0, ptr %slot monotonic, align 8",
    ] {
        let changed = IR.replace("reuse:", &format!("reuse:\n  {op}"));
        assert!(!accepted(&changed), "accepted {op}");
    }
    for decl in ["alloca i32, align 8", "alloca i64, i32 2, align 8"] {
        assert!(!accepted(&IR.replacen("alloca i64, align 8", decl, 1)));
    }
    assert!(!accepted(
        &IR.replace("load double", "load volatile double")
    ));
    assert!(!accepted(&IR.replace("load double", "load i32")));
    assert!(!accepted(&IR.replace(
        "store i64 %data, ptr %item",
        "store i64 %data, ptr %slot"
    )));
    assert!(!accepted(&IR.replace(
        "br label %end",
        "indirectbr ptr blockaddress(@probe, %end), [label %end]"
    )));
}

#[test]
fn missing_reentry_evidence_and_exhaustion_fail_closed() {
    assert!(!proof(IR, 0, 50_000, 50_000));
    assert!(!proof(IR, 2, 50_000, 50_000));
    assert!(!accepted(&IR.replace(" returns_twice", "")));
    assert!(!proof(IR, 1, 0, 50_000));
    assert!(!proof(IR, 1, 20, 50_000));
    assert!(!proof(IR, 1, 50_000, 0));
    assert!(!proof(IR, 1, 50_000, 10));
}

#[test]
fn every_switch_arity_checks_every_destination() {
    for cases in 0..=6 {
        for observed in 0..=cases {
            let mut edges = verum_common::Text::new();
            let mut blocks = verum_common::Text::new();
            for i in 0..=cases {
                if i != 0 {
                    edges.push_str(&format!("i32 {i}, label %dest{i} "));
                }
                blocks.push_str(&format!("dest{i}:\n  ret void\n"));
            }
            let mut ir = IR.to_owned();
            let begin = ir.find("switch i32").unwrap();
            let end = ir.find("tail:").unwrap();
            ir.replace_range(
                begin..end,
                &format!("switch i32 %choice, label %dest0 [ {edges} ]\n{blocks}"),
            );
            assert!(accepted(&ir));
            let label = format!("dest{observed}:");
            let ir = ir.replace(
                &label,
                &format!("{label}\n  %used = load i64, ptr %slot, align 8"),
            );
            assert!(
                !accepted(&ir),
                "missed successor {observed} of {cases} cases"
            );
        }
    }
}
