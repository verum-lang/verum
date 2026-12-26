//! Run with `cargo bench -p verum_vbc --bench interpreter_benchmarks`.
//!
//! A unit of throughput is one loop iteration. The paired addition loops
//! each execute two adds and two moves. The wrapping Fibonacci workload
//! crosses from inline to boxed values and is reported separately.
//! Times include fresh VM state, checks and thread-local value cleanup.

#[path = "interpreter_benchmarks/programs.rs"]
mod programs;

use criterion::{BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use programs::Arithmetic;
use std::hint::black_box;

fn bench_dispatch_loop(c: &mut Criterion) {
    let mut group = c.benchmark_group("dispatch_loop");
    for n in [100, 1_000, 10_000, 100_000] {
        let program = programs::sum(n);
        group.throughput(Throughput::Elements(n as u64));
        group.bench_function(BenchmarkId::new("loop", n), |b| {
            b.iter(|| black_box(program.run_checked()));
        });
    }
    group.finish();
}

fn bench_arith(c: &mut Criterion) {
    let mut group = c.benchmark_group("arith_dispatch");
    for n in [1_000, 10_000, 100_000] {
        group.throughput(Throughput::Elements(n as u64));
        for (name, shape) in [
            ("add_inline", Arithmetic::Inline),
            ("add_boxed_lhs", Arithmetic::BoxedLhs),
            ("fibonacci_wrapping", Arithmetic::WrappingFibonacci),
        ] {
            let program = programs::arithmetic(n, shape);
            group.bench_function(BenchmarkId::new(name, n), |b| {
                b.iter(|| black_box(program.run_checked()));
            });
        }
    }
    group.finish();
}

fn bench_dispatch_comprehensive(c: &mut Criterion) {
    let mut group = c.benchmark_group("dispatch_comprehensive");
    for n in [1_000, 10_000, 50_000] {
        group.throughput(Throughput::Elements(n as u64));
        let sum = programs::sum(n);
        let fibonacci = programs::arithmetic(n, Arithmetic::WrappingFibonacci);
        group.bench_function(BenchmarkId::new("loop", n), |b| {
            b.iter(|| black_box(sum.run_checked()));
        });
        group.bench_function(BenchmarkId::new("fibonacci_wrapping", n), |b| {
            b.iter(|| black_box(fibonacci.run_checked()));
        });
    }
    group.finish();
}

criterion_group!(
    benches,
    bench_dispatch_loop,
    bench_arith,
    bench_dispatch_comprehensive,
);
criterion_main!(benches);
