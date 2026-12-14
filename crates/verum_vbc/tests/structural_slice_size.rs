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
