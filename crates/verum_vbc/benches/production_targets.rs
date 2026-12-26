//! Compare cold VBC sum and nested loops with Rust host functions, and
//! measure a wrapping integer recurrence. Module encoding, validation and
//! reference results are outside the timer. Each VBC iteration includes a
//! fresh interpreter state, execution, result checks and cleanup. The
//! state_creation case measures time, not the interpreter's resident size.

#[path = "production_targets/programs.rs"]
mod programs;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use std::hint::black_box;
use std::sync::Arc;
use std::time::Duration;
use verum_vbc::interpreter::InterpreterState;

#[inline(never)]
fn native_sum_loop(n: i64) -> i64 {
    let mut sum: i64 = 0;
    let mut i: i64 = 0;
    while i < n {
        sum = sum.wrapping_add(i);
        i += 1;
    }
    sum
}

#[inline(never)]
fn native_nested_loop(n: i64) -> i64 {
    let mut sum: i64 = 0;
    let mut i: i64 = 0;
    while i < n {
        let mut j: i64 = 0;
        while j < n {
            sum += 1;
            j += 1;
        }
        i += 1;
    }
    sum
}

// ============================================================================
// Benchmarks
// ============================================================================

fn bench_vbc_vs_native(c: &mut Criterion) {
    let mut group = c.benchmark_group("production_target_runtime");
    group.warm_up_time(Duration::from_secs(2));
    group.measurement_time(Duration::from_secs(5));

    // Sum loop comparison
    for n in [1000i64, 10000, 100000] {
        group.throughput(Throughput::Elements(n as u64));

        let program = programs::sum(n);
        assert_eq!(native_sum_loop(n), program.expected);
        group.bench_with_input(BenchmarkId::new("vbc_sum", n), &n, |b, _| {
            b.iter(|| black_box(program.run_checked()));
        });

        group.bench_with_input(BenchmarkId::new("native_sum", n), &n, |b, &n| {
            b.iter(|| black_box(native_sum_loop(black_box(n))))
        });
    }

    group.finish();
}

fn bench_nested_loop(c: &mut Criterion) {
    let mut group = c.benchmark_group("production_target_nested");
    group.warm_up_time(Duration::from_secs(2));

    for n in [50i64, 100, 200] {
        let total_ops = n * n;
        group.throughput(Throughput::Elements(total_ops as u64));

        let program = programs::nested(n);
        assert_eq!(native_nested_loop(n), program.expected);
        group.bench_with_input(BenchmarkId::new("vbc_nested", n), &n, |b, _| {
            b.iter(|| black_box(program.run_checked()));
        });

        group.bench_with_input(BenchmarkId::new("native_nested", n), &n, |b, &n| {
            b.iter(|| black_box(native_nested_loop(black_box(n))))
        });
    }

    group.finish();
}

fn bench_arith_throughput(c: &mut Criterion) {
    let mut group = c.benchmark_group("production_target_arith");

    for n in [1000i64, 10000, 50000] {
        group.throughput(Throughput::Elements(n as u64));

        let program = programs::arithmetic(n);
        group.bench_with_input(BenchmarkId::new("vbc_arith", n), &n, |b, _| {
            b.iter(|| black_box(program.run_checked()));
        });
    }

    group.finish();
}

fn bench_interpreter_memory_overhead(c: &mut Criterion) {
    let mut group = c.benchmark_group("production_target_memory");

    // Measure InterpreterState creation overhead
    group.bench_function("state_creation", |b| {
        let program = programs::sum(100);
        b.iter(|| black_box(InterpreterState::new(Arc::clone(&program.module))));
    });

    group.finish();
}

criterion_group!(
    benches,
    bench_vbc_vs_native,
    bench_nested_loop,
    bench_arith_throughput,
    bench_interpreter_memory_overhead,
);
criterion_main!(benches);
