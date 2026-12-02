//! A returned record can retain a borrow of a static record or scalar.
#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn nested_shared_record_and_scalar_borrows_select_their_physical_storage() {
    source_image::run(r#"
        type Token is { id: Int };
        type Tokens is { record: &Token, count: &Int };
        static TOKEN: Token = Token { id: 61 };
        static COUNT: Int = 12;

        fn wrap(record: &Token, count: &Int) -> Tokens {
            Tokens { record: record, count: count }
        }
        fn saved() -> Tokens { wrap(&TOKEN, &COUNT) }
        fn record(tokens: &Tokens) -> &Token { tokens.record }
        fn count(tokens: &Tokens) -> &Int { tokens.count }
        @main
        fn main() -> Int {
            let tokens = saved();
            let object = record(&tokens);
            let scalar = count(&tokens);
            object.id + *scalar
        }
    "#);
}

#[test]
fn native_workers_read_the_same_initialized_program_cell() {
    let directory = tempfile::tempdir().unwrap();
    let ir = directory.path().join("cells.ll");
    let image = directory.path().join("cells.dylib");
    let exported = ["verum_runtime_init", "__verum_static_init", "cells.read_program"];
    source_image::run_with(r#"
        module cells;
        static ROOT: Int = 73;
        public fn read_program() -> Int { *(&ROOT) }
        @main
        fn main() -> Int { read_program() }
    "#, |module| {
        for name in exported {
            module.get_function(name).unwrap().set_linkage(verum_llvm::module::Linkage::External);
        }
        module.print_to_file(&ir).unwrap();
    });
    let mut link = std::process::Command::new("clang");
    link.args(["-dynamiclib", "-nostdlib", "-lSystem", "-Wl,-dead_strip"]);
    for symbol in exported {
        link.arg(format!("-Wl,-exported_symbol,_{symbol}"));
    }
    let output = link.arg(&ir).arg("-o").arg(&image).output().unwrap();
    assert!(output.status.success(), "{}", verum_common::Text::from_utf8_lossy(&output.stderr));
    // SAFETY: this test emitted and linked the three exact signatures above.
    // Both workers join before the library containing the functions is unloaded.
    unsafe {
        let library = libloading::Library::new(&image).unwrap();
        library.get::<unsafe extern "C" fn()>(b"verum_runtime_init").unwrap()();
        library.get::<unsafe extern "C" fn()>(b"__verum_static_init").unwrap()();
        let read = *library.get::<unsafe extern "C" fn() -> i64>(b"cells.read_program").unwrap();
        let ready = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let worker = || { ready.wait(); read() };
            let first = scope.spawn(worker);
            let second = scope.spawn(worker);
            assert_eq!(first.join().unwrap(), 73);
            assert_eq!(second.join().unwrap(), 73);
        });
    }
}
