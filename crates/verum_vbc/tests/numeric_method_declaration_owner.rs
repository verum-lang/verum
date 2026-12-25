//! T1701: a numeric storage width does not identify an inherent method declaration.
#![cfg(feature = "codegen")]

use verum_common::{List, Shared, Text};
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::instruction::Instruction;
use verum_vbc::interpreter::Interpreter;
use verum_vbc::module::VbcModule;

// Distinct source bodies make wrong-owner selection observable before any
// byte conversion intrinsic or array-to-List coercion is involved.
const DECLARATIONS: &str = r#"
implement UInt64 {
    public fn to_be_bytes(self) -> [Byte; 8] { let bytes: [Byte; 8] = [17; 8]; bytes }
}
implement USize {
    public fn to_be_bytes(self) -> List<Byte> { [37, 41] }
}
implement Int64 {
    public fn to_be_bytes(self) -> [Byte; 8] { let bytes: [Byte; 8] = [29; 8]; bytes }
}
implement ISize {
    public fn to_be_bytes(self) -> List<Byte> { [43, 47] }
}
"#;

// T5376: a missing local must fail at the receiver, before a later use
// of the result or a same-named free function can change the diagnosis.
#[test]
fn unknown_scalar_place_cannot_select_an_existing_method_body() {
    use verum_vbc::codegen::CodegenErrorKind;

    for (prefix, expression) in [
        ("", "absent.to_be_bytes(); 71"),
        ("", "let result = absent.to_be_bytes(); 71"),
        ("", "let result = absent.to_be_bytes(); result[0] as Int"),
        ("fn bytes() -> Int { 17 }", "absent.bytes()"),
    ] {
        let source = format!(
            r#"{DECLARATIONS}
{prefix}
fn probe() -> Int {{
    let x: USize = 7;
    {expression}
}}
"#
        );
        let ast = Parser::new(&source)
            .parse_module()
            .expect("receiver syntax");
        for owner in ["main", "numeric_owner"] {
            let result = VbcCodegen::with_config(CodegenConfig::new(owner)).compile_module(&ast);
            let Err(error) = result else {
                panic!("{owner}: missing receiver accepted in {expression}");
            };
            assert!(
                matches!(&error.kind, CodegenErrorKind::UndefinedVariable(name) if name == "absent"),
                "{owner}: {expression}: {error}"
            );
            let span = error.span.expect("missing receiver span");
            assert_eq!(&source[span.start as usize..span.end as usize], "absent");
        }
    }
}

#[test]
fn declared_receivers_keep_local_implicit_static_and_mounted_dispatch() {
    check(
        r#"
module child { public fn read() -> Int { 11 } }
mount child as selected;
type Holder is { value: Int };
implement Holder {
    fn make(value: Int) -> Holder { Holder { value } }
    fn read(&self) -> Int { self.value }
    fn forward(&self) -> Int { self.read() }
}
fn probe() -> Int {
    let local = Holder.make(51);
    local.forward() + child.read() + selected.read()
}
"#,
        73,
    );
}

fn compile(source: &str) -> VbcModule {
    let ast = Parser::new(source)
        .parse_module()
        .expect("numeric owner syntax");
    VbcCodegen::with_config(CodegenConfig::new("numeric_owner"))
        .compile_module(&ast)
        .expect("numeric owner compilation")
}

fn roundtrip(module: &VbcModule) -> VbcModule {
    verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(module).expect("serialize source module"),
    )
    .expect("deserialize source module")
}

fn calls(module: &VbcModule, entry: verum_vbc::module::FunctionId) -> List<Text> {
    let function = module.get_function(entry).expect("entry descriptor");
    let start = function.bytecode_offset as usize;
    let end = start + function.bytecode_length as usize;
    verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end])
        .expect("decode source instructions")
        .iter()
        .filter_map(|instruction| match instruction {
            Instruction::Call { func_id, .. } | Instruction::CallG { func_id, .. } => module
                .get_function(verum_vbc::module::FunctionId(*func_id))
                .and_then(|f| module.get_string(f.name))
                .map(|name| format!("Call#{func_id} {name}").into()),
            Instruction::CallM { method_id, .. } => module
                .get_string(verum_vbc::StringId(*method_id))
                .map(|name| format!("CallM {name}").into()),
            _ => None,
        })
        .collect()
}

fn check(source: &str, expected: i64) {
    let module = compile(source);
    for function in &module.functions {
        if function.bytecode_length > 0
            && let Some(name) = module.get_string(function.name)
            && name.ends_with(".to_be_bytes")
        {
            eprintln!(
                "declared body {name}: {:?}",
                function.params.first().map(|p| &p.type_ref)
            );
        }
    }
    let mut failures = List::<Text>::new();
    for (phase, module) in [("source", module.clone()), ("wire", roundtrip(&module))] {
        let entry = module
            .functions
            .iter()
            .find(|function| {
                module
                    .get_string(function.name)
                    .is_some_and(|name| name == "probe" || name == "numeric_owner.probe")
            })
            .expect("exact probe declaration")
            .id;
        let selected = calls(&module, entry);
        eprintln!("{phase} selected calls: {selected:?}");
        match Interpreter::new(Shared::new(module).into_arc()).execute_function(entry) {
            Ok(value) if value.is_int() && value.as_i64() == expected => {}
            result => failures.push(
                format!("{phase}: expected {expected}, got {result:?}; calls={selected:?}").into(),
            ),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn unsigned_probe(receiver: &str, declarations: &str) -> Text {
    format!(
        r#"{DECLARATIONS}
{declarations}
fn probe() -> Int {{
    let value: USize = 1;
    let mut bytes = {receiver}.to_be_bytes();
    bytes.push(97);
    (bytes[0] as Int) * 100 + bytes.len()
}}
"#
    )
    .into()
}

#[test]
fn static_calls_use_the_declared_numeric_bodies() {
    check(
        &format!(
            r#"{DECLARATIONS}
fn probe() -> Int {{
    let unsigned = UInt64.to_be_bytes(1);
    let signed = Int64.to_be_bytes(-1);
    let mut size = USize.to_be_bytes(1);
    let mut ssize = ISize.to_be_bytes(-1);
    size.push(97);
    ssize.push(101);
    (unsigned[0] as Int) + (signed[0] as Int) + (size[0] as Int)
        + (ssize[0] as Int) + size.len() + ssize.len()
}}
"#
        ),
        132,
    );
}

#[test]
fn unsigned_instance_retains_usize_list_declaration() {
    check(&unsigned_probe("value", ""), 3703);
}

#[test]
fn unsigned_cast_retains_usize_list_declaration() {
    check(&unsigned_probe("(1 as USize)", ""), 3703);
}

#[test]
fn unsigned_alias_retains_its_declared_target() {
    check(
        &unsigned_probe("(1 as SizeAlias)", "type SizeAlias is USize;"),
        3703,
    );
}

#[test]
fn signed_instance_retains_isize_list_declaration() {
    check(
        &format!(
            r#"{DECLARATIONS}
fn probe() -> Int {{
    let value: ISize = -1;
    let mut bytes = value.to_be_bytes();
    bytes.push(97);
    (bytes[0] as Int) * 100 + bytes.len()
}}
"#
        ),
        4303,
    );
}

#[test]
fn fixed_width_owners_keep_their_own_declared_bodies() {
    check(
        &format!(
            r#"{DECLARATIONS}
fn probe() -> Int {{
    let unsigned: UInt64 = 1;
    let signed: Int64 = -1;
    let a = unsigned.to_be_bytes();
    let b = signed.to_be_bytes();
    (a[0] as Int) * 100 + (b[0] as Int)
}}
"#
        ),
        1729,
    );
}

#[test]
fn typed_fixed_array_and_list_return_carriers_are_independently_valid() {
    check(
        r#"
fn fixed() -> [Byte; 8] { let bytes: [Byte; 8] = [17; 8]; bytes }
fn flexible() -> List<Byte> { [37, 41] }
fn probe() -> Int {
    let a = fixed();
    let mut b = flexible();
    b.push(97);
    (a[0] as Int) * 10000 + (b[0] as Int) * 100 + b.len()
}
"#,
        173703,
    );
}

#[test]
fn signed_alias_and_parentheses_keep_the_declared_target() {
    check(
        &format!(
            r#"{DECLARATIONS}
type SignedSize is ISize;
type SignedAlias is SignedSize;
fn probe() -> Int {{
    let value: SignedAlias = -1;
    let mut bytes = (value).to_be_bytes();
    bytes.push(97);
    (bytes[0] as Int) * 100 + bytes.len()
}}
"#,
        ),
        4303,
    );
}

#[test]
fn parameter_spelling_selects_the_method_and_its_result_before_value_copy() {
    let integer = "implement Int { fn encode(self) -> Text { \"short\" } }";
    let wide = "implement Int64 { fn encode(self) -> Int { self as Int } }";
    for (first, second) in [(integer, wide), (wide, integer)] {
        check(
            &format!(
                r#"
{first}
{second}
fn distance(a: Int64, b: Int64) -> Int {{
    let diff = a.encode() - (b).encode();
    if diff < 0 {{ 0 - diff }} else {{ diff }}
}}
fn label(a: Int) -> Text {{
    let text = a.encode();
    text
}}
fn probe() -> Int {{
    if label(1) == "short" {{ distance(3_i64, 17_i64) + distance(9_i64, 4_i64) }} else {{ 0 }}
}}
"#,
            ),
            19,
        );
    }
}

#[test]
fn signed_and_unsigned_pointer_parameters_preserve_their_own_copy_results() {
    check(
        r#"
implement ISize { fn magnitude(self) -> Int { self as Int } }
implement USize { fn magnitude(self) -> Text { "unsigned" } }
fn distance(a: ISize, b: ISize) -> Int {
    let diff = a.magnitude() - b.magnitude();
    if diff < 0 { 0 - diff } else { diff }
}
fn label(a: USize) -> Text { let result = a.magnitude(); result }
fn probe() -> Int {
    if label(1 as USize) == "unsigned" { distance(3 as ISize, 17 as ISize) } else { 0 }
}
"#,
        14,
    );
}

#[test]
fn reversed_declaration_order_keeps_same_width_owners_separate() {
    check(
        r#"
implement ISize { public fn to_be_bytes(self) -> List<Byte> { [43, 47] } }
implement Int64 {
    public fn to_be_bytes(self) -> [Byte; 8] { let bytes: [Byte; 8] = [29; 8]; bytes }
}
implement USize { public fn to_be_bytes(self) -> List<Byte> { [37, 41] } }
implement UInt64 {
    public fn to_be_bytes(self) -> [Byte; 8] { let bytes: [Byte; 8] = [17; 8]; bytes }
}
fn probe() -> Int {
    let unsigned: UInt64 = 1;
    let signed: Int64 = -1;
    let size: USize = 1;
    let ssize: ISize = -1;
    let a = unsigned.to_be_bytes();
    let b = signed.to_be_bytes();
    let mut c = size.to_be_bytes();
    let mut d = ssize.to_be_bytes();
    c.push(97);
    d.push(101);
    (a[0] as Int) + (b[0] as Int) + (c[0] as Int)
        + (d[0] as Int) + c.len() + d.len()
}
"#,
        132,
    );
}

#[test]
fn borrowed_value_can_call_its_declared_by_value_method() {
    check(
        &format!(
            r#"{DECLARATIONS}
fn read(value: &USize) -> Int {{
    let bytes = value.to_be_bytes();
    (bytes[0] as Int) * 100 + bytes.len()
}}
fn probe() -> Int {{ let value: USize = 29; read(&value) }}
"#,
        ),
        3702,
    );
}

#[test]
fn declared_reference_receiver_keeps_its_reference_carrier() {
    check(
        r#"
implement USize { fn owner_read(&self) -> Int { (*self as Int) + 13 } }
fn read(value: &USize) -> Int { value.owner_read() }
fn probe() -> Int { let value: USize = 29; read(&value) }
"#,
        42,
    );
}

#[test]
fn unrelated_qualified_suffix_cannot_replace_a_builtin_declaration() {
    check(
        r#"
module foreign {
    type USize is { marker: Int };
    implement USize { public fn to_be_bytes(self) -> List<Byte> { [37, 41] } }
}
type SizeAlias is USize;
fn probe() -> Int { (1 as SizeAlias).to_be_bytes().len() }
"#,
        8,
    );
}

#[test]
fn float_declarations_keep_their_own_width_and_body() {
    check(
        r#"
implement Float32 {
    public fn to_be_bytes(self) -> [Byte; 4] { let bytes: [Byte; 4] = [53; 4]; bytes }
}
implement Float64 {
    public fn to_be_bytes(self) -> [Byte; 8] { let bytes: [Byte; 8] = [61; 8]; bytes }
}
fn probe() -> Int {
    let narrow: Float32 = 1.0 as Float32;
    let wide: Float64 = 1.0;
    let a = narrow.to_be_bytes();
    let b = wide.to_be_bytes();
    (a[0] as Int) * 10000 + (b[0] as Int) * 100 + a.len() * 10 + b.len()
}
"#,
        536148,
    );
}

#[test]
fn borrowed_by_value_numeric_method_receives_the_value_not_the_reference_tag() {
    check(
        r#"
implement USize { fn owner_copy(self) -> Int { (self as Int) + 13 } }
fn read(value: &USize) -> Int { value.owner_copy() }
fn probe() -> Int { let value: USize = 29; read(&value) }
"#,
        42,
    );
}

#[test]
fn bodyless_numeric_declaration_keeps_existing_builtin_fallback() {
    check(
        r#"
implement USize { public fn to_be_bytes(self) -> List<Byte>; }
fn probe() -> Int {
    let value: USize = 1;
    value.to_be_bytes().len()
}
"#,
        8,
    );
}

#[test]
fn bodyless_numeric_alias_keeps_existing_builtin_fallback() {
    check(
        r#"
implement USize { public fn to_be_bytes(self) -> List<Byte>; }
type SizeAlias is USize;
fn probe() -> Int { (1 as SizeAlias).to_be_bytes().len() }
"#,
        8,
    );
}

#[test]
fn empty_source_body_is_still_an_executable_declaration() {
    check(
        r#"
implement USize { public fn to_be_bytes(self) -> Unit {} }
fn probe() -> Int {
    let value: USize = 1;
    if value.to_be_bytes() == () { 42 } else { -1 }
}
"#,
        42,
    );
}

fn derivative_probe(declarations: &str, binding: &str, expression: &str) -> Text {
    format!(
        r#"{declarations}
fn probe() -> Int {{
    {binding}
    @vbc(GRAD_BEGIN, value);
    let primal: Float = {expression};
    let tape: Int = @vbc(GRAD_END, primal);
    let derivative: Float = @vbc(GRAD_BACKWARD, tape, 1.0);
    (derivative * 1000.0) as Int
}}
"#,
    )
    .into()
}

#[test]
fn generic_float_input_keeps_its_tape_node_through_typed_copy() {
    check(
        r#"
fn square(x: Float) -> Float { x * x }
fn three(x: Float) -> Float { 3.0 }
fn gradient<T, F: fn(T) -> Float>(f: F, x: T, seed: Float) -> Float {
    @vbc(GRAD_BEGIN, x);
    let value = f(x);
    let tape: Int = @vbc(GRAD_END, value);
    @vbc(GRAD_BACKWARD, tape, seed)
}
fn probe() -> Int {
    if gradient(square, 3.0, 1.0) != 6.0 { return 1; }
    if gradient(square, 3.0, -2.0) != -12.0 { return 2; }
    if gradient(three, 3.0, 1.0) != 0.0 { return 3; }
    73
}
"#,
        73,
    );
}

#[test]
fn builtin_float_sine_retains_its_primitive_derivative() {
    check(
        &derivative_probe("", "let value: Float = 0.0;", "value.sin()"),
        1000,
    );
}

#[test]
fn ordinary_function_body_transfers_argument_and_return_tape_nodes() {
    check(
        &derivative_probe(
            "fn squared(value: Float) -> Float { value * value }",
            "let value: Float = 3.0;",
            "squared(value)",
        ),
        6000,
    );
}

#[test]
fn declared_float_body_owns_its_derivative_instead_of_the_method_name() {
    check(
        &derivative_probe(
            "implement Float { fn sin(self) -> Float { self * self } }",
            "let value: Float = 3.0;",
            "value.sin()",
        ),
        6000,
    );
}

#[test]
fn declared_float_alias_retains_its_body_derivative() {
    check(
        &derivative_probe(
            "type Scalar is Float; implement Float { fn sin(self) -> Float { self * self } }",
            "let value: Scalar = 3.0;",
            "value.sin()",
        ),
        6000,
    );
}

#[test]
fn declared_float_body_reads_the_referent_tape_node_through_cbgr() {
    check(
        &derivative_probe(
            "implement Float { fn sin(self) -> Float { self * self } }",
            "let value: Float = 3.0; let borrowed = &value;",
            "borrowed.sin()",
        ),
        6000,
    );
}

#[test]
fn declared_numeric_body_transfers_explicit_argument_tape_nodes() {
    check(
        &derivative_probe(
            "implement Float { fn scale(self, factor: Float) -> Float { self * factor } }",
            "let value: Float = 3.0; let receiver: Float = 2.0;",
            "receiver.scale(value)",
        ),
        2000,
    );
}

const RETURNED_SIZE_REFERENCE: &str = r#"
implement USize { fn to_be_bytes(self) -> List<Byte> { [37, 41] } }
fn borrowed() -> &USize { let value: USize = 29; &value }
"#;

#[test]
fn returned_numeric_reference_is_a_retained_thinref() {
    let source = compile(RETURNED_SIZE_REFERENCE);
    for (phase, module) in [("source", source.clone()), ("wire", roundtrip(&source))] {
        let entry = module.functions.iter()
            .find(|f| module.get_string(f.name) == Some("numeric_owner.borrowed"))
            .expect("exact borrowed producer").id;
        let mut interpreter = Interpreter::new(Shared::new(module).into_arc());
        let value = interpreter.execute_function(entry).expect("returned numeric reference");
        assert!(value.is_thin_ref(), "{phase}: {value:?}");
        let reference = value.try_as_thin_ref().expect("retained numeric cell is a direct ThinRef");
        assert!(interpreter.state.escape_cells.iter()
            .any(|cell| cell.get().cast::<u8>() == reference.ptr),
            "{phase}: returned reference must be owned by the escape-cell roster");
        // SAFETY: the live interpreter owns the matching initialized Value cell.
        let referent = unsafe { *reference.ptr.cast::<verum_vbc::value::Value>() };
        assert!(referent.is_int(), "{phase}: {referent:?}");
        assert_eq!(referent.as_i64(), 29, "{phase}");
    }
}

#[test]
fn returned_thinref_keeps_the_declared_numeric_method() {
    let source = format!(r#"{RETURNED_SIZE_REFERENCE}
fn probe() -> Int {{
    let value: &USize = borrowed();
    value.to_be_bytes().len()
}}
"#);
    let module = compile(&source);
    let entry = module.functions.iter()
        .find(|f| module.get_string(f.name) == Some("numeric_owner.probe"))
        .expect("exact probe");
    let start = entry.bytecode_offset as usize;
    let end = start + entry.bytecode_length as usize;
    let instructions = verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end])
        .expect("probe instructions");
    // By-value self receives exactly one checked read. Passing the address
    // into the scalar ABI or performing a second read is equally incorrect.
    let producer = module.find_function_by_name("numeric_owner.borrowed").expect("borrowed producer");
    assert_eq!(instructions.iter().filter(|i| matches!(i, Instruction::Deref { .. })).count(),
        1, "expected one managed scalar read: {instructions:?}");
    assert!(instructions.windows(6).any(|chain| matches!(chain, [
        Instruction::Call { dst: returned, func_id, .. },
        Instruction::Mov { dst: binding, src },
        Instruction::ChkRef { ref_reg: checked },
        Instruction::Deref { dst: value, ref_reg },
        Instruction::CloneTyped { dst: owned, src: copied, type_ref },
        Instruction::CallM { method_id, receiver, .. },
    ] if *func_id == producer.0 && src == returned && checked == binding && ref_reg == checked
        && copied == value && *type_ref == verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::U64)
        && receiver == owned && module.get_string(verum_vbc::StringId(*method_id))
            == Some("numeric_owner.USize.to_be_bytes"))), "{instructions:?}");
    assert!(!instructions.iter().any(|i| matches!(i, Instruction::MemExtended { sub_op, .. }
        if *sub_op == verum_vbc::instruction::MemSubOpcode::DerefValue as u8)), "{instructions:?}");
    check(&source, 2);
}

#[test]
fn returned_borrows_do_not_select_another_scalar_with_the_same_storage() {
    for (owner, expected) in [("USize", 37), ("UInt64", 17), ("ISize", 43), ("Int64", 29)] {
        for receiver in ["value", "(*value)"] {
            check(&format!(r#"
implement UInt64 {{ fn mark(self) -> Int {{ 17 }} }}
implement USize {{ fn mark(self) -> Int {{ 37 }} }}
implement Int64 {{ fn mark(self) -> Int {{ 29 }} }}
implement ISize {{ fn mark(self) -> Int {{ 43 }} }}
fn borrowed() -> &{owner} {{ let number: {owner} = 1; &number }}
fn probe() -> Int {{
    let value: &{owner} = borrowed();
    {receiver}.mark()
}}
"#), expected);
        }
    }
}

#[test]
fn explicitly_dereferenced_returned_numeric_reference_keeps_its_body() {
    check(&format!(r#"{RETURNED_SIZE_REFERENCE}
fn probe() -> Int {{
    let value: &USize = borrowed();
    (*value).to_be_bytes().len()
}}
"#), 2);
}

#[test]
fn returned_interior_numeric_reference_keeps_the_declared_method() {
    check(r#"
type Holder is { value: USize };
implement USize { fn to_be_bytes(self) -> List<Byte> { [37, 41] } }
fn borrowed(owner: &Holder) -> &USize { &owner.value }
fn probe() -> Int {
    let owner = Holder { value: 29 };
    let value: &USize = borrowed(&owner);
    value.to_be_bytes().len()
}
"#, 2);
}

#[test]
fn returned_thinref_preserves_a_declared_reference_self_carrier() {
    check(r#"
implement USize { fn to_be_bytes(&self) -> List<Byte> { [(*self as Byte), 41] } }
fn borrowed() -> &USize { let value: USize = 29; &value }
fn probe() -> Int {
    let value: &USize = borrowed();
    let bytes = value.to_be_bytes();
    (bytes[0] as Int) * 100 + bytes.len()
}
"#, 2902);
}

#[test]
fn a_returned_float_reference_refuses_unproved_gradient_provenance_after_slot_reuse() {
    let source = compile(r#"
implement Float { fn sin(self) -> Float { self * self } }
fn borrowed(value: Float) -> &Float { &value }
fn probe() -> Int {
    let value: Float = 3.0;
    @vbc(GRAD_BEGIN, value);
    let reference: &Float = borrowed(value);
    let previous: Float = value.sin();
    let primal: Float = reference.sin();
    let tape: Int = @vbc(GRAD_END, primal);
    let derivative: Float = @vbc(GRAD_BACKWARD, tape, 1.0);
    (derivative * 1000.0) as Int
}
"#);
    let entry = source.functions.iter()
        .find(|f| source.get_string(f.name) == Some("numeric_owner.probe"))
        .expect("exact gradient probe").id;
    assert_eq!(calls(&source, entry).iter()
        .filter(|call| call.as_str() == "CallM numeric_owner.Float.sin").count(), 2,
        "both same-value method calls must remain in the emitted probe");
    check_receiver_gradient_refusal(source, "returned Float reference loses tape provenance");
}

#[test]
fn a_constant_returned_borrow_does_not_poison_an_independent_gradient() {
    check(&derivative_probe(
        "fn constant() -> &Float { let number: Float = 3.0; &number }",
        "let value: Float = 3.0;",
        "value * (*constant())",
    ), 3000);
}

fn check_receiver_gradient_refusal(source: VbcModule, expected_reason: &str) {
    let mut failures = List::<Text>::new();
    for (phase, module) in [("source", source.clone()), ("wire", roundtrip(&source))] {
        let entry = module.functions.iter()
            .find(|f| module.get_string(f.name) == Some("numeric_owner.probe"))
            .expect("exact gradient probe").id;
        let result = Interpreter::new(Shared::new(module).into_arc()).execute_function(entry);
        if !matches!(&result, Err(verum_vbc::interpreter::InterpreterError::UnsupportedRuntimeOperation {
            operation, reason,
        }) if operation.as_str() == "reverse-mode differentiation" && reason.as_str() == expected_reason)
        {
            failures.push(format!("{phase}: expected {expected_reason}, got {result:?}").into());
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn returned_float_reference_runs_its_declared_body_outside_gradient_scopes() {
    for (parameter, body) in [("self", "self * self"), ("&self", "(*self) * (*self)")] {
        check(&format!(r#"
implement Float {{ fn sin({parameter}) -> Float {{ {body} }} }}
fn borrowed(value: Float) -> &Float {{ &value }}
fn probe() -> Int {{
    let reference: &Float = borrowed(3.0);
    (reference.sin() * 1000.0) as Int
}}
"#), 9000);
    }
}

#[test]
fn borrowed_float_self_refuses_an_unproved_dereference_tape_transfer() {
    check_receiver_gradient_refusal(compile(&derivative_probe(
        "implement Float { fn sin(&self) -> Float { (*self) * (*self) } }",
        "let value: Float = 3.0; let borrowed = &value;",
        "borrowed.sin()",
    )), "numeric method receiver provenance is unavailable");
}

#[test]
fn static_protocol_methods_follow_scalar_identity_in_both_directions() {
    check(r#"
        type Stamp is protocol { fn stamp() -> Int; };
        implement Stamp for Byte { fn stamp() -> Int { 37 } }
        implement Stamp for ISize { fn stamp() -> Int { 11 } }
        implement Stamp for UInt64 { fn stamp() -> Int { 5 } }
        fn probe() -> Int {
            UInt8.stamp() * 100 + Int64.stamp() * 10 + USize.stamp()
        }
    "#, 3815);
    check(r#"
        type Stamp is protocol { fn stamp() -> Int; };
        implement Stamp for UInt8 { fn stamp() -> Int { 43 } }
        implement Stamp for USize { fn stamp() -> Int { 7 } }
        implement Stamp for Int { fn stamp() -> Int { 19 } }
        fn probe() -> Int { Byte.stamp() * 100 + UInt64.stamp() * 10 + ISize.stamp() }
    "#, 4389);
}

#[test]
fn static_scalar_alias_does_not_capture_a_nominal_homonym() {
    check(r#"
        type Stamp is protocol { fn stamp() -> Int; };
        implement Stamp for Byte { fn stamp() -> Int { 17 } }
        module records {
            public type UInt8 is { value: Int };
            implement UInt8 { public fn stamp() -> Int { 91 } }
            public fn read() -> Int { UInt8.stamp() }
        }
        fn probe() -> Int { UInt8.stamp() * 100 + records.read() }
    "#, 1791);
}

#[test]
fn safe_narrow_receivers_read_the_callers_value_slot() {
    check(r#"
        type Read is protocol { fn read(&self) -> Int; };
        implement Read for Byte { fn read(&self) -> Int { *self as Int } }
        fn forwarded(value: &UInt8) -> Int { *value as Int }
        fn probe() -> Int {
            let direct: UInt8 = 229 as UInt8;
            direct.read() * 1000 + forwarded(&direct)
        }
    "#, 229229);
}

#[test]
fn a_numeric_argument_cannot_supply_a_safe_reference_to_native_memory() {
    let module = compile("public fn read(p: &UInt8) -> Int { *p as Int }");
    for module in [module.clone(), roundtrip(&module)] {
        let entry = module.find_function_by_name("numeric_owner.read").expect("read body");
        let mut vm = Interpreter::new(Shared::new(module).into_arc());
        let error = vm.execute_function_with_args(entry, &[verum_vbc::Value::from_i64(229)]).unwrap_err();
        assert!(matches!(error, verum_vbc::interpreter::InterpreterError::InvalidOperand { .. }), "{error:?}");
    }
}

#[test]
fn a_forwarded_native_reference_loads_only_its_declared_scalar() {
    let module = compile("public fn read(p: &Int32) -> Int { *p as Int }");
    let mut native = [-12345_i32, 0x11223344_i32];
    for module in [module.clone(), roundtrip(&module)] {
        let entry = module.find_function_by_name("numeric_owner.read").expect("read body");
        let mut vm = Interpreter::new(Shared::new(module).into_arc());
        let value = vm.execute_function_with_args(entry, &[
            verum_vbc::Value::from_ptr(native.as_mut_ptr().cast::<u8>()),
        ]).expect("foreign scalar read");
        assert_eq!(value.try_as_i64(), Some(-12345));
    }
}

#[test]
fn a_foreign_call_result_keeps_its_declared_reference_width() {
    let source = compile(r#"
        @ffi("external") extern { fn source() -> &mut Int32; }
        fn read() -> Int { unsafe { *source() as Int } }
    "#);
    for module in [source.clone(), roundtrip(&source)] {
        let f = module.get_function(module.find_function_by_name("numeric_owner.read").unwrap()).unwrap();
        let start = f.bytecode_offset as usize;
        let code = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[start..start + f.bytecode_length as usize],
        ).unwrap();
        assert!(code.iter().any(|op| matches!(op,
            Instruction::MemExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::MemSubOpcode::DerefScalarRef as u8
                    && operands.last() == Some(&(verum_vbc::types::TypeId::I32.0 as u8)))), "{code:?}");
    }
}

#[test]
fn narrow_foreign_references_preserve_bool_and_unicode_value_tags() {
    let source = compile("public fn bit(p: &Bool) -> Bool { *p } public fn letter(p: &Char) -> Char { *p }");
    for module in [source.clone(), roundtrip(&source)] {
        let bit = module.find_function_by_name("numeric_owner.bit").unwrap();
        let letter = module.find_function_by_name("numeric_owner.letter").unwrap();
        let mut vm = Interpreter::new(Shared::new(module).into_arc());
        let mut native_bit = [1u8, 0xCC];
        let mut native_chars = [u32::from('λ'), 0x12345678];
        let actual_bit = vm.execute_function_with_args(bit, &[
            verum_vbc::Value::from_ptr(native_bit.as_mut_ptr()),
        ]).unwrap();
        let actual_letter = vm.execute_function_with_args(letter, &[
            verum_vbc::Value::from_ptr(native_chars.as_mut_ptr().cast::<u8>()),
        ]).unwrap();
        assert!(actual_bit.is_bool() && actual_bit.as_bool());
        assert_eq!(actual_letter.bits(), verum_vbc::Value::from_char('λ').bits());
    }
}

#[test]
fn shadowed_alias_uses_its_own_method_and_restores_the_outer_binding() {
    check(
        &format!(
            r#"{DECLARATIONS}
type Word is USize;
type Count is Word;
fn probe() -> Int {{
    let value: Count = 5;
    let inner = {{
        let value: UInt64 = 6;
        let buffer = value.to_be_bytes();
        buffer[0] as Int
    }};
    let mut parts = value.to_be_bytes();
    parts.push(53);
    inner * 10000 + (parts[0] as Int) * 100 + parts.len()
}}
"#
        ),
        173703,
    );
}

#[test]
fn unrelated_local_method_does_not_inherit_the_previous_scalar_owner() {
    check(
        &format!(
            r#"{DECLARATIONS}
type Label is {{ code: Int }};
implement Label {{
    public fn to_be_bytes(self) -> Int {{ self.code }}
}}
fn probe() -> Int {{
    let value: USize = 1;
    let inner = {{
        let value = Label {{ code: 73 }};
        value.to_be_bytes()
    }};
    let bytes = value.to_be_bytes();
    inner + (bytes[0] as Int)
}}
"#
        ),
        110,
    );
}

#[test]
fn cast_through_an_alias_does_not_keep_the_initializers_method_owner() {
    check(
        &format!(
            r#"{DECLARATIONS}
type Size is ISize;
type Count is Size;
fn probe() -> Int {{
    let initial: Int64 = -1;
    let mut changed = ((initial as Count)).to_be_bytes();
    changed.push(79);
    let fixed = initial.to_be_bytes();
    (fixed[0] as Int) * 10000 + (changed[0] as Int) * 100 + changed.len()
}}
"#
        ),
        294303,
    );
}
