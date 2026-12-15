#![cfg(feature = "codegen")]
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction,
    codegen::{CodegenConfig, VbcCodegen},
    instruction::CbgrSubOpcode,
    interpreter::Interpreter,
};

fn verify(source: &str, name: &str, lengths: usize) {
    verify_in("measure", source, name, lengths)
}

fn verify_in(owner: &str, source: &str, name: &str, lengths: usize) {
    let source = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new(owner))
        .compile_module(&source)
        .unwrap();
    let serialized = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&serialized).unwrap();
    for (route, module) in [("source", module), ("wire", wire)] {
        let method = module
            .get_function(
                module
                    .find_function_by_name(&format!("{owner}.{name}"))
                    .unwrap(),
            )
            .unwrap();
        let start = method.bytecode_offset as usize;
        let body = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[start..start + method.bytecode_length as usize],
        )
        .unwrap();
        let count=body.iter().filter(|i|matches!(i,Instruction::CbgrExtended{sub_op,..} if *sub_op==CbgrSubOpcode::SliceLen.to_byte())).count();
        assert_eq!(count, lengths, "{route} {name}");
        let entry = module
            .find_function_by_name(&format!("{owner}.probe"))
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let result = vm.execute_function(entry).unwrap();
        assert_eq!(result.try_as_i64(), Some(73), "{route} {name}");
    }
}

#[test]
fn empty_and_nonempty_views_share_the_structural_length_operation() {
    verify(
        r#"
    fn measure_input(values: &[Int]) -> Int {
        if values.is_empty() { 70 } else { values.len() }
    }
    fn probe() -> Int {
        let data: [Int; 3] = [7, 11, 13];
        measure_input(&data[1..1]) + measure_input(&data[..])
    }
    "#,
        "measure_input",
        2,
    );
}

#[test]
fn a_declared_alias_keeps_the_slice_representation() {
    verify(
        r#"
    type Window is &[Int];
    fn measure_input(values: Window) -> Bool { values.is_empty() }
    fn probe() -> Int {
        let data: [Int; 3] = [7, 11, 13];
        if measure_input(&data[2..2]) && !measure_input(&data[..]) { 73 } else { 0 }
    }
    "#,
        "measure_input",
        1,
    );
}

#[test]
fn packed_array_projection_keeps_its_extent() {
    // A packed array is first projected to a slice with its declared stride.
    verify(
        r#"
    fn probe() -> Int {
        let data: [Byte; 3] = [7_u8, 11_u8, 13_u8];
        if data.is_empty() { 0 } else { 70 + data.len() }
    }
    "#,
        "probe",
        2,
    );
}

#[test]
fn a_nominal_slice_spelling_must_dispatch_its_own_methods() {
    verify(
        r#"
    type Slice is { value: Int };
    implement Slice {
        fn len(&self) -> Int { self.value }
        fn is_empty(&self) -> Bool { self.value == 73 }
    }
    fn probe() -> Int {
        let record = Slice { value: 73 };
        if record.is_empty() { record.len() } else { 0 }
    }
    "#,
        "probe",
        0,
    );
}

#[test]
fn an_explicit_slice_method_keeps_its_declared_body() {
    verify(
        r#"
    implement<T> [T] { public fn is_empty(&self) -> Bool { true } }
    fn measure_input(values: &[Int]) -> Bool { values.is_empty() }
    fn probe() -> Int {
        let data = [1,2,3];
        if measure_input(&data[..]) { 73 } else { 0 }
    }
    "#,
        "measure_input",
        0,
    );
}

#[test]
fn unknown_nominal_type_must_not_be_treated_as_a_slice() {
    use verum_vbc::codegen::CodegenErrorKind;
    let ast=Parser::new("type Plain is { payload:Int }; fn probe() -> Bool { let data = Plain { payload: 7 }; data.is_empty() }").parse_module().unwrap();
    let error = VbcCodegen::with_config(CodegenConfig::new("other"))
        .compile_module(&ast)
        .expect_err("undeclared method");
    assert!(
        matches!(&error.kind,CodegenErrorKind::UndefinedFunction(name) if name=="Plain.is_empty"),
        "{error:?}"
    );
}

#[test]
fn a_module_name_cannot_authorize_another_slice_implementation() {
    verify_in(
        "core.collections.slice",
        r#"
    module core.collections.slice;
    implement<T> [T] {
        public fn is_empty(&self) -> Bool { true }
        public fn len(&self) -> Int { 73 }
    }
    fn measure_input(values: &[Int]) -> Int {
        if values.is_empty() { values.len() } else { 0 }
    }
    fn probe() -> Int {
        let data = [1,2,3];
        measure_input(&data[..])
    }
    "#,
        "measure_input",
        0,
    );
}

#[test]
fn a_fixed_array_size_query_preserves_its_declared_methods() {
    verify(
        r#"
    implement<T> [T;3] {
        public fn is_empty(&self) -> Bool { true }
        public fn len(&self) -> Int { 73 }
    }
    fn probe() -> Int {
        let data: [Int; 3] = [1, 2, 3];
        if data.is_empty() { data.len() } else { 0 }
    }
    "#,
        "probe",
        0,
    );
}

#[test]
fn a_packed_array_method_precedes_the_slice_extension() {
    verify_in(
        "core.collections.slice",
        r#"
    module core.collections.slice;
    implement<T> [T] {
        public fn is_empty(&self) -> Bool { false }
        public fn len(&self) -> Int { 1 }
    }
    implement<T> [T;3] {
        public fn is_empty(&self) -> Bool { true }
        public fn len(&self) -> Int { 73 }
    }
    fn probe() -> Int {
        let data: [Byte; 3] = [1_u8, 2_u8, 3_u8];
        if data.is_empty() { data.len() } else { 0 }
    }
    "#,
        "probe",
        0,
    );
}

#[test]
fn unextended_packed_arrays_keep_their_zero_and_nonzero_extents() {
    // The packed receiver is projected to a view for each of the four queries.
    verify(
        r#"
    fn probe() -> Int {
        let values: [Int; 3] = [1, 2, 3];
        let empty: [Int; 0] = [];
        if empty.is_empty() && !values.is_empty() { 70 + values.len() + empty.len() } else { 0 }
    }
    "#,
        "probe",
        4,
    );
}

#[test]
fn an_array_extension_requires_the_declared_extent() {
    use verum_vbc::codegen::CodegenErrorKind;
    let ast = Parser::new(
        r#"
    implement<T> [T;4] { public fn is_empty(&self) -> Bool { true } }
    fn probe() -> Bool {
        let data: [Int;3] = [1, 2, 3];
        data.is_empty()
    }
    "#,
    )
    .parse_module()
    .unwrap();
    let error = VbcCodegen::with_config(CodegenConfig::new("measure"))
        .compile_module(&ast)
        .expect_err("incompatible structural receiver");
    assert!(
        matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(reason)
        if reason.contains("no declared structural receiver of is_empty")),
        "{error:?}"
    );
}

#[test]
fn two_array_extents_do_not_share_a_size_implementation() {
    verify(
        r#"
    implement<T> [T;4] {
        public fn is_empty(&self) -> Bool { false }
        public fn len(&self) -> Int { 46 }
    }
    implement<T> [T;3] {
        public fn is_empty(&self) -> Bool { true }
        public fn len(&self) -> Int { 27 }
    }
    fn probe() -> Int {
        let left: [Int; 3] = [1, 2, 3];
        let right: [Int; 4] = [4, 5, 6, 7];
        if left.is_empty() && !right.is_empty() { left.len() + right.len() } else { 0 }
    }
    "#,
        "probe",
        0,
    );
}

#[test]
fn runtime_array_queries_keep_their_exact_operation_with_a_fixed_array_catalogue() {
    // A method on [T; N] installs the Array catalogue. It cannot turn
    // [T; _].len into open dispatch to every nominal len implementation.
    let source = Parser::new(
        r#"
        implement<T, const N: Int> [T; N] {
            public fn mark(&self) -> Int { 1 }
        }
        type Other is { value: Int };
        implement Other {
            fn len(&self) -> Int { self.value }
            fn is_empty(&self) -> Bool { false }
        }
        fn count_items<T>(items: [T; _]) -> Int {
            if items.is_empty() { 70 } else { items.len() }
        }
        fn count_pairs<K, V>(pairs: [(K, V); _]) -> Int { pairs.len() }
        fn probe() -> Int {
            count_items<Int>([]) + count_items<Int>([7])
                + count_pairs<Int, Int>([(1, 2), (2, 3)])
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("measure"))
        .compile_module(&source)
        .unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for (route, image) in [("source", module), ("wire", wire)] {
        let entry = image.find_function_by_name("measure.probe").unwrap();
        let reach = verum_vbc::reachability::analyze_with_roots(&image, &[entry.0]).unwrap();
        for method in ["len", "is_empty"] {
            assert!(
                !reach.called_method_names.contains(method),
                "{route}: {method}"
            );
            let other = image
                .find_function_by_name(&format!("measure.Other.{method}"))
                .unwrap();
            assert!(!reach.reachable_ids.contains(&other.0), "{route}: {method}");
        }
        for (name, count) in [("count_items", 2), ("count_pairs", 1)] {
            let id = image
                .find_function_by_name(&format!("measure.{name}"))
                .unwrap();
            assert!(reach.reachable_ids.contains(&id.0), "{route}: {name}");
            let function = image.get_function(id).unwrap();
            let start = function.bytecode_offset as usize;
            let body = verum_vbc::bytecode::decode_instructions(
                &image.bytecode[start..start + function.bytecode_length as usize],
            )
            .unwrap();
            assert_eq!(
                body.iter()
                    .filter(|op| matches!(op, Instruction::Len { .. }))
                    .count(),
                count,
                "{route}: {name}",
            );
        }
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(
            vm.execute_function(entry).unwrap().try_as_i64(),
            Some(73),
            "{route}"
        );
    }
}

#[test]
fn explicit_runtime_array_size_methods_keep_their_own_bodies() {
    verify(
        r#"
        implement<T> [T; _] {
            public fn is_empty(&self) -> Bool { true }
            public fn len(&self) -> Int { 73 }
        }
        fn measure_input<T>(items: [T; _]) -> Int {
            if items.is_empty() { items.len() } else { 0 }
        }
        fn probe() -> Int { measure_input<Int>([1, 2]) }
        "#,
        "measure_input",
        0,
    );
}
