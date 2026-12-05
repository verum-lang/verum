//! Lower and execute the regular List iteration declarations.
#![cfg(target_os = "macos")]
#[path = "../../verum_vbc/tests/fixtures/borrowed_list_iteration.rs"]
mod fixture;
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn native_borrowed_list_positions_survive_the_next_cursor_call() {
    let bytes = verum_vbc::serialize::serialize_module(&fixture::module()).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn indexing_a_shared_list_field_reads_the_selected_element() {
    let source = fixture::module_with_client(r#"
        type Entry is { prefix: Int, value: Int };
        type Page is { marker: Int, entries: List<Entry> };
        implement Page {
            fn entries(&self) -> &List<Entry> { &self.entries }
        }
        fn read(page: &Page) -> Int {
            if page.entries().len() != 2 { return 1; }
            page.entries()[0].value * 10 + page.entries()[1].value
        }
        fn main() -> Int {
            let entries: List<Entry> = [Entry { prefix: 5, value: 7 }, Entry { prefix: 11, value: 3 }];
            read(&Page { marker: 19, entries })
        }
    "#);
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [source, wire.clone()] {
        let entry = image.find_function_by_name("core.collections.list.main").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
    source_image::run_module(wire, |_| {});
}

#[test]
fn packed_byte_constructor_uses_the_declared_storage_allocator() {
    let module = fixture::module_with_client(r#"
        fn main() -> Int {
            let mut packed: List<Byte> = List<Byte>.with_capacity(3);
            packed.push(21 as Byte);
            packed.push(42 as Byte);
            let literal: List<Byte> = [21 as Byte, 42 as Byte];
            let mut ordinary: List<Byte> = @list_with_capacity(3);
            ordinary.push(21 as Byte); ordinary.push(42 as Byte);
            if @intrinsic("list_storage_stride", packed) == 1 &&
                @intrinsic("list_storage_stride", literal) == 1 &&
                @intrinsic("list_storage_stride", ordinary) == 8 &&
                packed.len() == 2 && ordinary[0] == packed[0] &&
                literal[1] == ordinary[1] && ordinary[1] == packed[1] { 73 } else { 1 }
        }
    "#);
    source_image::run_module(module, |_| {});
}

#[test]
fn a_generic_byte_list_publishes_its_mutated_bytes_at_the_darwin_write_boundary() {
    let module = fixture::module_with_client(r#"
        @ffi("libSystem.B.dylib")
        extern "C" { fn write(fd: Int32, data: *const Byte, count: Int) -> Int; }

        fn three<T>(a: T, b: T, c: T) -> List<T> {
            let mut values = List<T>.with_capacity(18);
            values.push(a); values.push(b); values.push(c);
            values
        }
        fn refused_with_live_positions(values: &List<Byte>) -> Bool {
            let first = &values[0];
            let last = &values[2];
            let refused = try { values.as_ptr(); false } recover |_| { true };
            refused && *first == 65_u8 && *last == 67_u8
        }
        fn signed_element_and_local(local: &Int16) -> Bool {
            let values: List<Int16> = [(-1050) as Int16, 300 as Int16];
            let first = &values[0];
            let last = &values[1];
            (*first as Int) == -1050 && (*last as Int) == 300 && (*local as Int) == -405
        }
        fn main() -> Int {
            let mut slots: List<Byte> = @list_with_capacity(3);
            slots.push(65_u8); slots.push(66_u8); slots.push(67_u8);
            let literal: List<Byte> = [65_u8,66_u8,67_u8];
            if @intrinsic("list_storage_stride", literal) != 1 ||
                unsafe { ptr_read<Byte>(literal.as_ptr().offset(2)) } != 67_u8 { return 6; }
            if !refused_with_live_positions(&slots) { return 3; }
            let refused = try { slots.as_mut_ptr(); false } recover |_| { true };
            if !refused || slots[1] != 66_u8 { return 4; }
            let narrow = (-405) as Int16;
            if !signed_element_and_local(&narrow) { return 9; }
            let mut cell: List<UInt32> = [42_u32];
            unsafe { ptr_write<UInt32>(cell.as_mut_ptr(),3_000_000_000_u32); }
            if cell[0] != 3_000_000_000_u32 { return 5; }
            let mut values = three(65_u8, 66_u8, 67_u8);
            let data = values.as_mut_ptr();
            unsafe { ptr_write<Byte>(data.offset(1), 120_u8); }
            let read = values.as_ptr();
            if values[1] != 120_u8 { return 7; }
            if unsafe { ptr_read<Byte>(read.offset(2)) } != 67_u8 { return 8; }
            if write(1 as Int32, read, 3) == 3 { 73 } else { 2 }
        }
    "#);
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let image = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
    let output = source_image::execute_module(image, |_| {});
    assert_eq!(output.status.code(), Some(73), "{}", verum_common::Text::from_utf8_lossy(&output.stderr));
    assert_eq!(output.stdout, b"AxC");
}

#[test]
fn packed_element_keeps_its_address_at_the_darwin_write_boundary() {
    let module = fixture::module_with_client(r#"
        @ffi("libSystem.B.dylib")
        extern "C" { fn write(fd: Int32, data: &Byte, count: Int) -> Int; }

        fn middle(values: &mut List<Byte>) -> &mut Byte { &mut values[1] }

        fn emit(value: &mut Byte) -> Int {
            *value = 97 as Byte;
            write(1 as Int32, value, 1)
        }

        fn main() -> Int {
            let mut packed: List<Byte> = List<Byte>.with_capacity(3);
            packed.push(65 as Byte);
            packed.push(66 as Byte);
            packed.push(67 as Byte);
            let count = emit(middle(&mut packed));
            if count == 1 && packed[0] == 65 as Byte && packed[1] == 97 as Byte &&
                packed[2] == 67 as Byte { 73 } else { 1 }
        }
    "#);
    let output = source_image::execute_module(module, |_| {});
    assert_eq!(output.status.code(), Some(73));
    assert_eq!(output.stdout, b"a");
}

#[test]
fn packed_exchange_rejects_a_word_outside_the_byte_range() {
    let module = fixture::module_with_client(r#"
        fn exchange(values: &mut List<Byte>, wide: &mut Int) {
            @intrinsic("swap", wide, &mut values[1]);
        }
        fn main() -> Int {
            let mut values: List<Byte> = List<Byte>.with_capacity(3);
            values.push(11 as Byte);
            values.push(99 as Byte);
            values.push(44 as Byte);
            let mut wide = 300;
            let refused = try { exchange(&mut values, &mut wide); 0 } recover |_| { 1 };
            if refused != 1 || wide != 300 || values[1] != 99 as Byte { return 2; }
            wide = 42;
            exchange(&mut values, &mut wide);
            if values[0] == 11 as Byte && values[1] == 42 as Byte &&
                values[2] == 44 as Byte && wide == 99 { 73 } else { 3 }
        }
    "#);
    source_image::run_module(module, |_| {});
}

#[test]
fn both_legacy_element_encodings_execute_natively_from_vbc_2_69() {
    for annotated in [false, true] {
        source_image::run_module(fixture::legacy_read(annotated), |_| {});
    }
}
