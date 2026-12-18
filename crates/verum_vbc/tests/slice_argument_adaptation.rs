//! T2842: selected slice formals preserve a borrow's logical data and extent.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

fn compile(source: &str, unit: bool) -> Result<VbcModule, verum_vbc::codegen::CodegenError> {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("slice_argument"));
    if unit {
        compiler.collect_unit_declarations(&[&ast])?;
        compiler.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)?;
        compiler.finalize_module_from_state()
    } else {
        compiler.compile_module(&ast)
    }
}

fn run(source: &str, expected: i64) {
    for unit in [false, true] {
        let module = compile(source, unit).unwrap_or_else(|error| panic!("unit={unit}: {error}"));
        let wire = verum_vbc::deserialize::deserialize_module(
            &verum_vbc::serialize::serialize_module(&module).unwrap(),
        )
        .unwrap();
        for module in [module, wire] {
            verum_vbc::validate::validate_module(&module).unwrap();
            let entry = module
                .find_function_by_name("slice_argument.probe")
                .unwrap();
            let value = Interpreter::new(module.into())
                .execute_function(entry)
                .unwrap();
            assert_eq!(value.try_as_i64(), Some(expected), "unit={unit}");
        }
    }
}

#[test]
fn inferred_and_packed_arrays_reach_the_same_slice_contract() {
    for binding in [
        "let values = [7, 3, 1];",
        "let values: [Int; 3] = [7, 3, 1];",
        "let values: List<Int> = [7, 3, 1];",
    ] {
        run(
            &format!(
                r#"
            fn inspect(values: &[Int]) -> Int {{ values.len() + values[0] + values[2] }}
            fn probe() -> Int {{ {binding} inspect(&values) }}
        "#
            ),
            11,
        );
    }
}

#[test]
fn mutable_slice_argument_updates_the_original_collection() {
    for binding in [
        "let mut values = [7, 3, 1];",
        "let mut values: [Int; 3] = [7, 3, 1];",
    ] {
        run(
            &format!(
                r#"
            fn replace(values: &mut [Int]) -> Int {{ values[1] = 19; values.len() }}
            fn probe() -> Int {{ {binding} let count = replace(&mut values); count + values[1] }}
        "#
            ),
            22,
        );
    }
}

#[test]
fn inherited_method_borrows_an_inferred_fixed_buffer() {
    run(
        r#"
        type Reader is protocol {
            fn read(&mut self, bytes: &mut [Byte]) -> Int;
            fn buffered(&mut self) -> Int {
                let mut tmp = [0_u8; 1024];
                let count = self.read(&mut tmp);
                count + (tmp[1023] as Int)
            }
        };
        type Source is { marker: Byte };
        implement Reader for Source {
            fn read(&mut self, bytes: &mut [Byte]) -> Int {
                bytes[1023] = self.marker;
                bytes.len()
            }
        }
        fn probe() -> Int { let mut source = Source { marker: 73_u8 }; source.buffered() }
        "#,
        1097,
    );
}

#[test]
fn protocol_slice_calls_preserve_the_contents_of_borrowed_literals() {
    run(
        r#"
        type Reader is protocol {
            fn read(&self, bytes: &[Byte]) -> Int;
            fn read_byte(&self, byte: Byte) -> Int { self.read(&[byte]) }
        };
        type Digest is {};
        implement Reader for Digest {
            fn read(&self, bytes: &[Byte]) -> Int {
                let mut total = bytes.len();
                let mut index = 0;
                while index < bytes.len() {
                    total = 10 * total + (bytes[index] as Int);
                    index += 1;
                }
                total
            }
        }
        fn next_byte(counter: &mut Int) -> Byte {
            *counter += 1;
            *counter as Byte
        }
        fn read_pair(reader: &Reader, counter: &mut Int) -> Int {
            reader.read(&[next_byte(counter), next_byte(counter)])
        }
        fn probe() -> Int {
            let reader = Digest {};
            let mut counter = 0;
            let pair = read_pair(&reader, &mut counter);
            pair + counter + reader.read_byte(5)
        }
        "#,
        229,
    );
}

#[test]
fn a_forward_call_uses_declared_slice_inputs_before_its_result_is_inferred() {
    run(
        r#"
        fn forward(total: &mut Int, byte: Byte) {
            accumulate(total, &[byte, 3_u8]);
        }
        fn accumulate(total: &mut Int, bytes: &[Byte]) {
            let mut index = 0;
            while index < bytes.len() {
                *total = *total * 10 + (bytes[index] as Int);
                index += 1;
            }
        }
        fn probe() -> Int {
            let mut total = 1;
            forward(&mut total, 7_u8);
            total
        }
        "#,
        173,
    );
}

#[test]
fn a_borrowed_literal_constructs_each_element_in_the_selected_slice_type() {
    run(
        r#"
        type Oid is {};
        implement Oid {
            fn read(arcs: &[UInt32]) -> Int {
                if arcs.len() == 0 { return 0; }
                (arcs[0] as Int) + (arcs[arcs.len() - 1] as Int)
            }
        }
        fn replace(values: &mut [Byte]) -> Int {
            values[0] = 17_u8;
            (values[0] as Int) + (values[1] as Int)
        }
        fn probe() -> Int {
            Oid.read(&[1, 3, 101, 112]) + Oid.read(&[]) + Oid.read(&[1024; 2])
                + replace(&mut [9, 201])
        }
        "#,
        2379,
    );
}

#[test]
fn slice_context_rejects_rigid_elements_out_of_range_values_and_shared_borrows() {
    for body in [
        "let values: [Int; 2] = [1, 3]; inspect(&values)",
        "let values: [Int; 2] = [1, 3]; let saved = &values[..]; inspect(saved)",
        "inspect(&[1, 3_i64])",
        "inspect(&[1, -1])",
        "inspect(&[1, 4294967296])",
        "inspect(&[-1; 2])",
        "write(&[1, 3])",
    ] {
        let source = format!("fn inspect(values: &[UInt32]) -> Int {{ values.len() }}
            fn write(values: &mut [UInt32]) -> Int {{ values.len() }}
            fn probe() -> Int {{ {body} }}");
        for unit in [false, true] {
            let error = compile(&source, unit).expect_err(body);
            assert!(error.to_string().contains("slice") || error.to_string().contains("array element"),
                "{body}, unit={unit}: {error}");
        }
    }
}

#[test]
fn existing_subslices_keep_their_offset_when_forwarded() {
    run(
        r#"
        fn inspect(values: &[Int]) -> Int { values.len() + values[0] }
        fn forward(values: &[Int]) -> Int { inspect(values) }
        fn probe() -> Int {
            let values = [71, 7, 3, 1];
            forward(&values[1..3])
        }
    "#,
        9,
    );
}

#[test]
fn generic_slice_formals_bind_the_actual_element_before_materialization() {
    for call in [
        "measure(&values)",
        "measure<Int>(&values)",
        "forward(&values)",
    ] {
        run(
            &format!(
                r#"
            fn measure<T>(values: &[T]) -> Int {{ values.len() }}
            fn forward<T>(values: &[T]) -> Int {{ measure(values) }}
            fn probe() -> Int {{ let values = [7, 3, 1]; {call} }}
        "#
            ),
            3,
        );
    }
}

#[test]
fn saved_array_and_list_borrows_keep_their_extent_and_data() {
    for binding in [
        "let values = [7, 3, 1];",
        "let values: [Int; 3] = [7, 3, 1];",
        "let values: List<Int> = [7, 3, 1];",
    ] {
        run(
            &format!(
                r#"
            fn inspect(values: &[Int]) -> Int {{ values.len() + values[0] + values[2] }}
            fn probe() -> Int {{
                {binding}
                let view_ref = &values;
                inspect(view_ref)
            }}
        "#
            ),
            11,
        );
    }
}

#[test]
fn declared_aliases_preserve_the_same_borrow_adaptation() {
    for binding in [
        "let values: Words = [7, 3, 1];",
        "let values: Bag = [7, 3, 1];",
    ] {
        run(
            &format!(
                r#"
            type Words is [Int; 3];
            type Bag is List<Int>;
            type View is &[Int];
            fn inspect(values: View) -> Int {{ values.len() + values[0] + values[2] }}
            fn probe() -> Int {{ {binding} let view_ref = &values; inspect(view_ref) }}
        "#
            ),
            11,
        );
    }
}

#[test]
fn generic_slice_arguments_cannot_disagree_on_the_element() {
    let source = r#"
        fn same<T>(left: &[T], right: &[T]) -> Int { left.len() + right.len() }
        fn probe() -> Int {
            let left = [1, 2];
            let right = [true, false];
            same(&left, &right)
        }
    "#;
    for unit in [false, true] {
        let error = compile(source, unit).expect_err("conflicting slice witnesses were accepted");
        assert!(
            error.to_string().contains("generic slice argument"),
            "unit={unit}: {error}"
        );
    }
}

#[test]
fn ordinary_record_references_do_not_become_slices() {
    run(
        r#"
        type Storage is { value: Int };
        fn read(value: &Storage) -> Int { value.value }
        fn probe() -> Int { let value = Storage { value: 73 }; read(&value) }
    "#,
        73,
    );
}

#[test]
fn incompatible_elements_mutability_and_lookalike_storage_are_rejected() {
    // Establish the homonymous record through an ordinary reference before
    // testing slice refusal. Its initializer uses contextual construction.
    run(
        r#"
        type List<T> is { item: T };
        fn read(value: &List<Int>) -> Int { value.item }
        fn probe() -> Int { let value: List<Int> = List { item: 73 }; read(&value) }
    "#,
        73,
    );
    for (source, reason) in [
        (
            r#"fn accept(value: &mut [Byte]) -> Int { value.len() }
            fn probe() -> Int { let mut value = [0_i8; 8]; accept(&mut value) }"#,
            "element differs",
        ),
        (
            r#"fn accept(value: &mut [Byte]) -> Int { value.len() }
            fn probe() -> Int { let value = [0_u8; 8]; accept(&value) }"#,
            "mutable source borrow",
        ),
        (
            r#"fn accept(value: &[Int]) -> Int { value.len() }
            fn probe() -> Int { let value = [true, false]; accept(&value) }"#,
            "element differs",
        ),
        (
            r#"fn accept(value: &mut [Int]) -> Int { value.len() }
            fn probe() -> Int { let value = [1, 2]; accept(&value) }"#,
            "mutable source borrow",
        ),
        (
            r#"type List<T> is { item: T };
            fn accept(value: &[Int]) -> Int { value.len() }
            fn probe() -> Int { let value: List<Int> = List { item: 1 }; accept(&value) }"#,
            "supported collection borrow",
        ),
    ] {
        for unit in [false, true] {
            let error =
                compile(source, unit).expect_err("an incompatible source acquired slice authority");
            assert!(error.to_string().contains(reason), "unit={unit}: {error}");
        }
    }
}

#[test]
fn selected_list_parameter_supplies_a_fresh_locals_element_type() {
    for binding in [
        "let mut bytes = List.new();",
        "let mut bytes: List<Byte> = List.new();",
        "let bytes: List<Bool> = [true]; let mut bytes = List.new();",
    ] {
        run(
            &format!(
                r#"
                type Bytes is List<Byte>;
                type Reader is protocol {{
                    fn fill(&mut self, bytes: &mut Bytes) -> Int;
                    fn collect(&mut self) -> Int {{
                        {binding}
                        let count = self.fill(&mut bytes);
                        count + inspect(&bytes)
                    }}
                }};
                type Source is {{ value: Byte }};
                implement Reader for Source {{
                    fn fill(&mut self, bytes: &mut Bytes) -> Int {{
                        bytes.push(self.value);
                        1
                    }}
                }}
                fn inspect(bytes: &[Byte]) -> Int {{ (bytes[0] as Int) + bytes.len() }}
                fn probe() -> Int {{
                    let mut source = Source {{ value: 213_u8 }};
                    source.collect()
                }}
            "#
            ),
            215,
        );
    }
}

#[test]
fn list_borrow_does_not_replace_an_existing_element_or_guess_one_from_a_slice() {
    let declarations = r#"
        fn fill(bytes: &mut List<Byte>) { bytes.push(213_u8); }
        fn booleans(values: &mut List<Bool>) { values.push(true); }
        fn inspect(bytes: &[Byte]) -> Int { bytes.len() }
    "#;
    for (body, reason) in [
        (
            "let mut bytes: List<Bool> = [true]; fill(&mut bytes);",
            "List borrow differs",
        ),
        (
            "let mut bytes = List.new(); fill(&mut bytes); booleans(&mut bytes);",
            "List borrow differs",
        ),
        (
            "let mut bytes = List.new(); fill(&bytes);",
            "mutable List parameter",
        ),
        ("let bytes = List.new(); fill(&mut bytes);", "mutable local"),
        (
            "let bytes = List.new(); inspect(&bytes);",
            "source element declaration",
        ),
        (
            "let mut bytes = List.new(); bytes.push(true); fill(&mut bytes); inspect(&bytes);",
            "source element declaration",
        ),
    ] {
        let source = format!("{declarations} fn probe<A>(value: A) {{ {body} }}");
        for unit in [false, true] {
            let error = compile(&source, unit).expect_err("accepted unsupported List borrow");
            assert!(
                error.to_string().contains(reason),
                "unit={unit}, body={body}: {error}"
            );
        }
    }
}

#[test]
fn a_bounded_method_on_a_field_establishes_its_fresh_output_list() {
    let source = r#"
        type Reader is protocol {
            fn fill(&mut self, marker: Byte, out: &mut List<Byte>) -> Int;
        };
        type Other is protocol {
            fn fill(&mut self, marker: Byte, out: &mut List<Bool>) -> Int;
        };
        type Source is ();
        implement Reader for Source {
            fn fill(&mut self, marker: Byte, out: &mut List<Byte>) -> Int {
                out.push(marker);
                1
            }
        }
        type FlagSource is ();
        implement Other for FlagSource {
            fn fill(&mut self, marker: Byte, out: &mut List<Bool>) -> Int {
                out.push(marker != 0_u8);
                1
            }
        }
        type Chunk<R: Reader> is { reader: R };
        implement<R: Reader> Chunk<R> {
            fn collect(&mut self) -> Int {
                let mut buf = List.new();
                let count = self.reader.fill(97_u8, &mut buf);
                count + inspect(&buf)
            }
        }
        fn inspect(bytes: &[Byte]) -> Int { bytes[0] as Int }
        fn probe() -> Int {
            let mut chunk = Chunk { reader: Source() };
            chunk.collect()
        }
    "#;
    run(source, 98);
    let wrong = source.replace("R: Reader", "R: Other")
        .replace("reader: Source()", "reader: FlagSource()");
    for unit in [false, true] {
        let error = compile(&wrong, unit).unwrap_err();
        assert!(error.to_string().contains("slice"), "unit={unit}: {error}");
    }
}

#[test]
fn borrowed_fixed_array_literals_bind_generic_slice_parameters() {
    let source = r#"
        fn count_slice<T>(slice: &[T]) -> Int { slice.len() }
        fn weighted<T>(slice: &[T], pick: fn(T) -> Int) -> Int {
            slice.len() * 100 + pick(slice[0]) + pick(slice[slice.len() - 1])
        }
        fn probe() -> Int {
            let a = count_slice(&[-0.5773502691896257, 0.5773502691896257]);
            let b = weighted(&[-3.0, 0.0, 5.0], |v| if v < 0.0 { 1 } else { 7 });
            let c = weighted(&[11; 3], |v| v);
            a + b + c
        }
    "#;
    // a = 2; b = 300 + 1 + 7 = 308; c = 300 + 11 + 11 = 322 => total = 632
    run(source, 632);

    for bad_body in [
        "count_slice(&[1.0, true])",
        "count_slice(&[])",
    ] {
        let bad = format!(
            "fn count_slice<T>(slice: &[T]) -> Int {{ slice.len() }}\nfn probe() -> Int {{ {bad_body} }}"
        );
        for unit in [false, true] {
            let error = compile(&bad, unit)
                .expect_err("heterogeneous or empty unconstrained slice literal must fail closed");
            assert!(
                error.to_string().contains("slice")
                    || error.to_string().contains("evidence")
                    || error.to_string().contains("infer"),
                "unit={unit}, bad={bad_body}: {error}"
            );
        }
    }
}

#[test]
fn generic_static_from_slice_binds_borrowed_fixed_array_literals() {
    let source = r#"
        type Bucket<T> is { count: Int };
        implement<T> Bucket<T> {
            fn from_slice(slice: &[T]) -> Bucket<T> {
                Bucket { count: slice.len() }
            }
        }
        fn probe() -> Int {
            let x = Bucket.from_slice(&[-0.5773502691896257, 0.5773502691896257]);
            let w = Bucket.from_slice(&[1.0, 1.0, 1.0]);
            let r = Bucket.from_slice(&[2.5; 4]);
            x.count * 100 + w.count * 10 + r.count
        }
    "#;
    run(source, 234);

    for bad_body in [
        "let _ = Bucket.from_slice(&[1.0, true]); 0",
        "let _ = Bucket.from_slice(&[]); 0",
    ] {
        let bad = format!(
            "type Bucket<T> is {{ count: Int }};\nimplement<T> Bucket<T> {{ fn from_slice(slice: &[T]) -> Bucket<T> {{ Bucket {{ count: slice.len() }} }} }}\nfn probe() -> Int {{ {bad_body} }}"
        );
        for unit in [false, true] {
            let error = compile(&bad, unit)
                .expect_err("heterogeneous or empty unconstrained static from_slice literal must fail closed");
            assert!(
                error.to_string().contains("slice")
                    || error.to_string().contains("evidence")
                    || error.to_string().contains("infer"),
                "unit={unit}, bad={bad_body}: {error}"
            );
        }
    }
}

const OPERATIONS: &str = r#"
    type Operation is Fill { buf: &mut [Byte] } | Inspect { buf: &[Byte] };
    fn put(buf: &mut [Byte], value: Int) -> Int { buf[0] = value as Byte; buf[0] as Int }
    fn read(buf: &[Byte]) -> Int { buf[0] as Int }
    fn queue(op: &mut Operation, tag: Int) -> Int {
        match op {
            Operation.Fill { buf } => put(*buf, tag),
            Operation.Inspect { buf } => read(*buf),
        }
    }
"#;

#[test]
fn an_exclusive_operation_forwards_its_own_buffer() {
    run(
        &format!(
            r#"{OPERATIONS}
            fn probe() -> Int {{
                let mut output = [7_u8, 3_u8];
                let input = [11_u8, 17_u8];
                let mut operation = Operation.Fill {{ buf: &mut output[..] }};
                let mut other = Operation.Inspect {{ buf: &input[..] }};
                let written = queue(&mut operation, 31);
                written + queue(&mut other, 0) + (output[0] as Int)
            }}"#
        ),
        73,
    );
}

#[test]
fn a_shared_operation_cannot_write_through_a_nested_buffer() {
    for unit in [false, true] {
        for mutation in ["put(*buf, tag)", "{ let alias = *buf; put(alias, tag) }"] {
            let bad = OPERATIONS
                .replace("op: &mut Operation", "op: &Operation")
                .replace("put(*buf, tag)", mutation);
            let error = compile(&bad, unit)
                .err()
                .expect("shared operation must not supply mutable slice access");
            assert!(
                error
                    .to_string()
                    .contains("a mutable slice parameter requires a mutable source borrow"),
                "{error}"
            );
        }
    }
}
#[test]
fn mutable_batch_updates_the_original_buffer() {
    run(
        &format!(
            r#"{OPERATIONS}
        fn submit(ops: &mut [(Operation, Int)]) -> Int {{
            let tag = ops[0].1;
            queue(&mut ops[0].0, tag)
        }}
        fn probe() -> Int {{
            let mut output = [7_u8, 3_u8];
            let mut batch = [(Operation.Fill {{ buf: &mut output[..] }}, 36)];
            let written = submit(&mut batch);
            written + (output[0] as Int) + 1
        }}"#
        ),
        73,
    );
}

#[test]
fn a_shared_operation_can_still_observe_its_buffer() {
    let source = OPERATIONS
        .replace("op: &mut Operation", "op: &Operation")
        .replace("put(*buf, tag)", "read(*buf)");
    run(
        &format!(
            r#"{source}
        fn probe() -> Int {{
            let mut output = [73_u8, 3_u8];
            let op = Operation.Fill {{ buf: &mut output[..] }};
            queue(&op, 0)
        }}"#
        ),
        73,
    );
}

#[test]
fn an_annotation_cannot_grant_write_access_even_without_a_consumer() {
    let nested = OPERATIONS
        .replace("op: &mut Operation", "op: &Operation")
        .replace("put(*buf, tag)", "{ let alias: &mut [Byte] = *buf; 0 }");
    let annotation = "a mutable reference annotation requires a mutable source borrow";
    for (source, diagnostic) in [
        (
            "fn probe(source: &[Byte]) -> Int { let alias: &mut [Byte] = source; 0 }",
            "a mutable slice parameter requires a mutable source borrow",
        ),
        (
            "fn probe(source: &Int) -> Int { let alias: &mut Int = source; 0 }",
            annotation,
        ),
        (nested.as_str(), annotation),
    ] {
        for unit in [false, true] {
            let error = compile(source, unit)
                .err()
                .expect("the annotation itself must reject a shared source borrow");
            assert!(
                error.to_string().contains(diagnostic),
                "unit={unit}: {source}: {error}",
            );
        }
    }
}

#[test]
fn reference_annotations_preserve_exclusive_writes_and_shared_reads() {
    let source = OPERATIONS
        .replace(
            "put(*buf, tag)",
            "{ let alias: &mut [Byte] = *buf; put(alias, tag) }",
        )
        .replace("read(*buf)", "{ let alias: &[Byte] = *buf; read(alias) }");
    run(
        &format!(
            r#"{source}
            fn probe() -> Int {{
                let mut output = [7_u8, 3_u8];
                let input = [11_u8, 17_u8];
                let mut operation = Operation.Fill {{ buf: &mut output[..] }};
                let mut other = Operation.Inspect {{ buf: &input[..] }};
                let written = queue(&mut operation, 31);
                written + queue(&mut other, 0) + (output[0] as Int)
            }}"#
        ),
        73,
    );
}
