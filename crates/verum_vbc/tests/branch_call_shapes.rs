//! Guard the branch benchmark against timing failed or incomplete runs.
#[path = "../benches/dispatch_microbench/branch_program.rs"]
mod program;

#[test]
fn all_call_shapes_take_opposite_arms_at_the_threshold_and_one_above() {
    // Thresholds 510, 511 and 512 converge to the same result and branch
    // counts after 200,000 steps. Observe the immediate successor instead.
    for shape in program::SHAPES {
        for (steps, expected) in [(80, 511), (81, 516), (85, 512), (86, 505)] {
            let mut vm = program::vm_for_steps(shape, steps);
            let value = vm
                .execute_function(program::ENTRY)
                .expect("threshold returned");
            assert_eq!(
                value.try_as_i64(),
                Some(expected),
                "{shape:?}, step {steps}"
            );
        }
    }
}

#[test]
fn all_call_shapes_complete_the_same_recurrence_before_and_after_reset() {
    for shape in program::SHAPES {
        let mut vm = program::checked_vm(shape);
        vm.reset();
        program::execute_checked(&mut vm);
    }
}

/// Emit raw round, shape and elapsed nanoseconds on stdout, including warmup.
/// Rotate the first shape of each pair and reverse the order on its second run.
#[test]
#[ignore = "manual paired timing, run with --ignored --nocapture"]
fn paired_branch_measurement() {
    use program::{SHAPES, STEPS, checked_vm, execute_checked};
    use std::time::Instant;

    const WARMUP: usize = 2;
    const SAMPLES: usize = 20;
    let mut machines = SHAPES.map(checked_vm);
    let mut timings = [[0u128; SAMPLES]; SHAPES.len()];
    for round in 0..WARMUP + SAMPLES {
        for j in 0..SHAPES.len() {
            let position = if round % 2 == 0 {
                j
            } else {
                SHAPES.len() - 1 - j
            };
            let index = (round / 2 + position) % SHAPES.len();
            let vm = &mut machines[index];
            vm.reset();
            let start = Instant::now();
            execute_checked(vm);
            let ns = start.elapsed().as_nanos();
            println!("{round} {:?} {ns}", SHAPES[index]);
            if round >= WARMUP {
                timings[index][round - WARMUP] = ns;
            }
        }
    }
    for (shape, mut samples) in SHAPES.into_iter().zip(timings) {
        samples.sort_unstable();
        let middle = SAMPLES / 2;
        let median = (samples[middle - 1] + samples[middle]) as f64 / (2.0 * STEPS as f64);
        eprintln!("median_ns_per_step {shape:?} {median:.3}");
    }
}
