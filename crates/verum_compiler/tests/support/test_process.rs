//! Build a child filter from the Rust test path. Under panic-abort the
//! executing thread is named "main", even for a nested test function.
macro_rules! command {
    ($case:ident) => {{
        let _: fn() = $case;
        // libtest omits the crate segment in both unit and integration tests.
        let (_, name) = concat!(module_path!(), "::", stringify!($case))
            .split_once("::")
            .expect("test function in a crate");
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        child.args(["--exact", name, "--nocapture", "--test-threads=1"]);
        child
    }};
}

pub(super) use command;
