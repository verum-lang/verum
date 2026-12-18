//! Check that a scalar copy reads its source before a later write through the loan.
#![cfg(target_os = "macos")]

#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn locals_and_arguments_observe_the_value_at_the_time_of_the_read() {
    for ty in ["Int", "UInt32"] {
        for read in ["let first: Int = x;", "let first = identity(x);"] {
            let source = format!(
                r#"
                fn identity(n: Int) -> Int {{ n }}
                fn observe(x: &mut {ty}) -> Int {{
                    {read}
                    *x = 42;
                    if first == 31 && identity(x) == 42 {{ 73 }} else {{ 1 }}
                }}
                fn main() -> Int {{
                    let mut n: {ty} = 31;
                    observe(&mut n)
                }}
                "#
            );
            source_image::run(&source);
        }
    }
}

#[test]
fn record_and_sum_payloads_keep_the_old_unsigned_value() {
    source_image::run(
        r#"
        type Slot is { value: Int };
        type Output is Value(Int) | Empty;
        fn read(item: Output) -> Int {
            match item { Output.Value(n) => n, Output.Empty => 0 }
        }
        fn observe(value: &mut UInt32) -> Int {
            let slot = Slot { value };
            let first = Output.Value(value);
            *value = 42_u32;
            if slot.value == 4294967295 && read(first) == 4294967295
                && read(Output.Value(value)) == 42 { 73 } else { 2 }
        }
        fn main() -> Int {
            let mut n = 4294967295_u32;
            observe(&mut n)
        }
        "#,
    );
}

#[test]
fn an_assignment_loads_a_signed_word_before_the_source_changes() {
    source_image::run(
        r#"
        fn observe(x: &mut Int32) -> Int {
            let mut saved: Int = 0;
            saved = x;
            *x = 41_i32;
            if saved == -41 && *x == 41 { 73 } else { 3 }
        }
        fn main() -> Int {
            let mut n = -41_i32;
            observe(&mut n)
        }
        "#,
    );
}

#[test]
fn a_reference_valued_field_still_refers_to_the_original_storage() {
    source_image::run(
        r#"
        type Slot<T> is { value: T };
        fn write(value: &mut Int) {
            let slot = Slot { value };
            *slot.value = 73;
        }
        fn main() -> Int {
            let mut n = 31;
            write(&mut n);
            n
        }
        "#,
    );
}
