//! Exercise the actual Criterion programs without sampling the clock.

#[path = "../benches/production_targets/programs.rs"]
mod programs;

#[test]
fn zero_and_short_loops_reach_ret_with_exact_results() {
    // Even a zero-trip loop used to jump from the failed comparison to
    // the backedge, repeating until the VM exhausted its instruction limit.
    for (n, sum, nested, arithmetic) in [
        (0, 0, 0, 1),
        (1, 0, 1, 5),
        (3, 3, 9, 74),
        (10, 45, 100, 176_662),
    ] {
        assert_eq!(programs::sum(n).run_checked(), sum);
        assert_eq!(programs::nested(n).run_checked(), nested);
        assert_eq!(programs::arithmetic(n).run_checked(), arithmetic);
    }
}

#[test]
fn production_sizes_include_wrapping_and_boxed_results() {
    for n in [1_000, 10_000, 100_000] {
        assert_eq!(programs::sum(n).run_checked(), (0..n).sum::<i64>());
    }
    for n in [50, 100, 200] {
        assert_eq!(programs::nested(n).run_checked(), n * n);
    }
    // Reference values use signed 64-bit reduction after multiply-add,
    // with the remainder taking the sign of the dividend.
    for (n, expected) in [
        (1_000, 3_473_110_235_298_047_337),
        (10_000, -3_682_458_428_128_576_118),
        (50_000, -1_002_324_362_262_704_207),
    ] {
        let program = programs::arithmetic(n);
        assert_eq!(program.run_checked(), expected);
        assert_eq!(program.run_checked(), expected);
    }
}

#[test]
#[should_panic(expected = "InstructionLimitExceeded")]
fn an_execution_error_cannot_be_timed_as_success() {
    let mut program = programs::nested(3);
    program.instructions -= 1;
    program.run_checked();
}

#[test]
#[should_panic(expected = "wrong work count")]
fn a_short_run_with_the_right_answer_is_rejected() {
    let mut program = programs::sum(1);
    program.instructions += 1;
    program.run_checked();
}

#[test]
#[should_panic(expected = "wrong benchmark result")]
fn correct_work_with_the_wrong_answer_is_rejected() {
    let mut program = programs::arithmetic(3);
    program.expected += 1;
    program.run_checked();
}
