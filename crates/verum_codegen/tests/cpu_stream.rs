//! Execute the actual CPU stream declarations, including nested continuations
//! and failing tasks. The host and native paths use the same serialized module.
#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_vbc::{
    VbcModule, deserialize::deserialize_module_validated, serialize::serialize_module,
};

const STEPS: &str = r#"
type Step is { scale: Int, offset: Int };
implement CpuTask<Int> for Step {
    fn run(@noescape &self, @noescape input: &Int) -> Int {
        *input * self.scale + self.offset
    }
}
fn finish(n: Int) -> Int { n + 1 }
fn batch() -> List<Step> {
    let mut tasks: List<Step> = List.new();
    tasks.push(Step { scale: 1, offset: 5 });
    tasks.push(Step { scale: 3, offset: 0 });
    tasks.push(Step { scale: 1, offset: 2 });
    tasks
}
"#;

fn image(body: &str) -> VbcModule {
    joined_task::module_with_units(
        "math/advanced.vr",
        &format!("{STEPS}\n{body}"),
        &[
            (
                "math/gpu.vr",
                "mount:List DeviceId CPU_BASE GPU_BASE INDEX_MASK DeviceId.cpu DeviceId.gpu DeviceId.raw",
            ),
            (
                "math/advanced.vr",
                "mount:Shared mount:DeviceId CpuTask CpuStream CpuEvent CpuStream<T,Q>.new CpuStream<T,Q>.current CpuStream<T,Q>.completed CpuStream<T,Q>.drain with_stream record_event wait_event stream_synchronize",
            ),
        ],
    )
}

fn wire(module: &VbcModule) -> VbcModule {
    deserialize_module_validated(&serialize_module(module).unwrap()).unwrap()
}

#[test]
fn markers_stop_at_a_prefix_and_nested_streams_preserve_order() {
    let module = image(
        r#"
type Nested is { increment: Int };
implement CpuTask<Int> for Nested {
    fn run(@noescape &self, @noescape input: &Int) -> Int {
        let mut tasks: List<Step> = List.new();
        tasks.push(Step { scale: 1, offset: self.increment });
        let inner = CpuStream.new(DeviceId.cpu(), *input, tasks);
        with_stream(inner, finish)
    }
}
fn main() -> Int {
    let first = CpuStream.new(DeviceId.cpu(), 8, batch());
    let marker = record_event(&first, 1);
    let beginning = record_event(&first, 0);
    let queue = wait_event(first, &beginning);
    assert(queue.completed() == 0 && *queue.current() == 8);
    let after = wait_event(queue, &marker);
    assert(after.completed() == 1 && *after.current() == 13);
    let once = wait_event(after, &marker);
    assert(once.completed() == 1 && *once.current() == 13);
    let last = stream_synchronize(once);
    assert(last.completed() == 3 && *last.current() == 41);
    let value = with_stream(last, finish);
    assert(value == 42);
    let mut nested: List<Nested> = List.new();
    nested.push(Nested { increment: 8 });
    nested.push(Nested { increment: 20 });
    let outer = CpuStream.new(DeviceId.cpu(), value, nested);
    let answer = with_stream(outer, finish);
    assert(answer == 73);
    answer
}
"#,
    );
    joined_task::check_both_images(module.clone(), "core.math.advanced.main", 73);
    #[cfg(target_os = "macos")]
    source_image::run_module(wire(&module), |_| {});
}

fn refusal(body: &str, expected: &str) {
    let module = image(body);
    let loaded = wire(&module);
    for candidate in [module, loaded.clone()] {
        let entry = candidate
            .find_function_by_name("core.math.advanced.main")
            .unwrap();
        let mut vm =
            verum_vbc::interpreter::Interpreter::try_new_validated(candidate.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let error = vm.execute_function(entry).unwrap_err().to_string();
        assert!(error.contains(expected), "{expected}: {error}");
    }
    #[cfg(target_os = "macos")]
    {
        let run = source_image::execute_module(loaded, |_| {});
        // Native Assert writes a single line to stderr and exits with code 1.
        assert_eq!(run.status.code(), Some(1), "{expected}: {run:?}");
        assert_eq!(
            run.stderr.as_slice(),
            format!("Assertion failed: {expected}\n").as_bytes(),
            "{run:?}"
        );
        assert!(run.stdout.is_empty(), "{run:?}");
    }
}

#[test]
fn failed_dependencies_and_unsupported_devices_never_complete() {
    refusal(
        r#"
fn main() -> Int {
    let first = CpuStream.new(DeviceId.cpu(), 8, batch());
    let other = CpuStream.new(DeviceId.cpu(), 8, batch());
    let marker = record_event(&first, 1);
    let result = wait_event(other, &marker);
    result.completed()
}
"#,
        "event belongs to another CPU stream",
    );
    refusal(
        r#"
fn main() -> Int {
    let first = CpuStream.new(DeviceId.cpu(), 8, batch());
    let marker = record_event(&first, 4);
    let result = wait_event(first, &marker);
    result.completed()
}
"#,
        "invalid CPU stream position",
    );
    refusal(
        r#"
fn main() -> Int {
    let queue = CpuStream.new(DeviceId.gpu(0), 8, batch());
    with_stream(queue, finish)
}
"#,
        "CPU streams require the CPU device",
    );
    refusal(
        r#"
type Failure is { number: Int };
implement CpuTask<Int> for Failure {
    fn run(@noescape &self, @noescape input: &Int) -> Int {
        assert(self.number != 1, "CPU task failed");
        panic("ran a task after failure")
    }
}
fn main() -> Int {
    let mut failed: List<Failure> = List.new();
    failed.push(Failure { number: 1 });
    failed.push(Failure { number: 2 });
    let queue = CpuStream.new(DeviceId.cpu(), 8, failed);
    with_stream(queue, finish)
}
"#,
        "CPU task failed",
    );
}
