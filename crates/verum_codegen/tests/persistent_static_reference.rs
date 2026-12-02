//! A returned record can retain a borrow of a static record or scalar.
#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn pthread_reads_and_clears_the_key_created_in_an_aliased_static() {
    source_image::run(include_str!("../../verum_vbc/tests/fixtures/darwin_pthread_key.vr"));
}

#[test]
fn nested_shared_record_and_scalar_borrows_select_their_physical_storage() {
    source_image::run(
        r#"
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
    "#,
    );
}

#[test]
fn native_workers_share_program_cells_and_initialize_their_own_declared_statics() {
    let directory = tempfile::tempdir().unwrap();
    let ir = directory.path().join("cells.ll");
    let image = directory.path().join("cells.dylib");
    let exported = [
        "verum_runtime_init",
        "__verum_static_init",
        "cells.read_program",
        "cells.tick",
        "cells.thread_address",
        "cells.program_address",
        "cells.wide_address",
    ];
    let mut source = verum_common::Text::from("module cells;\n");
    for index in 0..256 {
        source.push_str(&format!("static PAD_{index}: Int = {index};\n"));
    }
    source.push_str(
        r#"
        static mut ROOT: Int = 73;
        @thread_local
        static mut COUNTER: Int = 29;
        @thread_local
        static mut WORDS: [Int; 3] = [0; 3];
        public fn read_program() -> Int { *(&ROOT) }
        public fn tick() -> Int {
            let previous = COUNTER;
            COUNTER = previous + 1;
            previous
        }
        public fn thread_address() -> *mut Int { unsafe { &mut COUNTER as *mut Int } }
        public fn program_address() -> *mut Int { unsafe { &mut ROOT as *mut Int } }
        public fn wide_address() -> *mut Int { unsafe { &mut WORDS as *mut Int } }
        @main
        fn main() -> Int {
            let address = thread_address();
            let root = program_address();
            let words = wide_address();
            if tick() == 29 && unsafe { *address } == 30 && unsafe { *root } == 73
                && unsafe { *words } == 0 { read_program() } else { 1 }
        }
    "#,
    );
    source_image::run_with(&source, |module| {
        assert!(module.get_globals().any(|global| {
            global
                .get_name()
                .to_str()
                .ok()
                .and_then(|name| name.strip_prefix("__verum_thread_static_"))
                .and_then(|slot| slot.parse::<u16>().ok())
                .is_some_and(|slot| slot > 255)
        }));
        for name in exported {
            module
                .get_function(name)
                .unwrap()
                .set_linkage(verum_llvm::module::Linkage::External);
        }
        module.print_to_file(&ir).unwrap();
    });
    let mut link = std::process::Command::new("clang");
    link.args(["-dynamiclib", "-nostdlib", "-lSystem", "-Wl,-dead_strip"]);
    for symbol in exported {
        link.arg(format!("-Wl,-exported_symbol,_{symbol}"));
    }
    let output = link.arg(&ir).arg("-o").arg(&image).output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        verum_common::Text::from_utf8_lossy(&output.stderr)
    );
    // SAFETY: the functions have the emitted signatures. Each raw pointer is
    // read and written on the originating live thread before unloading the image.
    unsafe {
        let library = libloading::Library::new(&image).unwrap();
        library
            .get::<unsafe extern "C" fn()>(b"verum_runtime_init")
            .unwrap()();
        let initialize = *library
            .get::<unsafe extern "C" fn()>(b"__verum_static_init")
            .unwrap();
        initialize();
        let read = *library
            .get::<unsafe extern "C" fn() -> i64>(b"cells.read_program")
            .unwrap();
        let tick = *library
            .get::<unsafe extern "C" fn() -> i64>(b"cells.tick")
            .unwrap();
        let address = *library
            .get::<unsafe extern "C" fn() -> *mut i64>(b"cells.thread_address")
            .unwrap();
        let wide = *library
            .get::<unsafe extern "C" fn() -> *mut i64>(b"cells.wide_address")
            .unwrap();
        let program = *library
            .get::<unsafe extern "C" fn() -> *mut i64>(b"cells.program_address")
            .unwrap();
        assert_eq!(tick(), 29);
        assert_eq!((*program(), *wide().add(2)), (73, 0));
        *program() = 81;
        *wide().add(2) = 17;
        initialize();
        assert_eq!(tick(), 30);
        let main_address = address() as usize;
        let ready = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let worker = || {
                let cell = address();
                ready.wait();
                assert_eq!(*wide().add(2), 0);
                *wide().add(2) = 41;
                assert_eq!((*cell, tick(), tick()), (29, 29, 30));
                *cell = 91;
                initialize();
                assert_eq!((read(), tick(), *cell, *wide().add(2)), (81, 91, 92, 41));
                cell as usize
            };
            let first = scope.spawn(worker);
            let second = scope.spawn(worker);
            let first = first.join().unwrap();
            let second = second.join().unwrap();
            assert_ne!(first, second);
            assert_ne!(main_address, first);
            assert_ne!(main_address, second);
        });
        assert_eq!((read(), tick(), *wide().add(2)), (81, 31, 17));
    }
}

#[test]
fn raw_managed_and_volatile_operations_observe_the_same_declared_scalar_bytes() {
    for source in [
        include_str!("../../verum_vbc/tests/fixtures/static_scalar_access.vr"),
        include_str!("../../verum_vbc/tests/fixtures/static_scalar_encoding.vr"),
    ] {
        let run = source_image::execute_module(source_image::module(source), |_| {});
        assert_eq!(run.status.code(), Some(0), "{}", verum_common::Text::from_utf8_lossy(&run.stderr));
    }
}
