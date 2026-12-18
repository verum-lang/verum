//! Immutable arguments use the same place and reference depth as an explicit borrow.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn direct_generic_and_indirect_calls_borrow_the_original_operand_once() {
    let probe = r#"
        type Cell is { first: Int, second: Int };
        static mut CALLS: Int = 0;
        fn next_value() -> Int { unsafe { CALLS += 1; } 17 }
        fn read(value: &Int) -> Int { *value }
        fn checked_read(value: &checked Int) -> Int { *value }
        fn forward<T>(value: &T) -> &T { value }
        fn through(f: fn(&Int) -> Int, cell: &Cell) -> Int { f(cell.second) }
        fn probe() -> Int {
            let cell = Cell { first: 3, second: 11 };
            let held = &cell.second;
            let a = *forward(next_value());
            let b = *forward(held);
            let c = through(read, &cell);
            let d = checked_read(cell.first);
            assert(unsafe { CALLS == 1 });
            let nested = forward<&Int>(held);
            assert(*(*nested) == 11);
            a + b + c + d
        }
    "#;
    let module = source::module_from_units("mod.vr", "mod.vr", probe, &[]);
    source::check_both_images(module, "core.probe", 42);
}

#[test]
fn direct_generic_calls_cannot_invent_exclusive_or_unsafe_access() {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    for parameter in ["&mut T", "&checked mut T", "&unsafe T", "&unsafe mut T"] {
        let text = format!(
            "unsafe fn consume<T>(value: {parameter}) {{}} fn probe() {{ unsafe {{ consume(73); }} }}"
        );
        let module = Parser::new(&text).parse_module().unwrap();
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("borrow").with_strict_codegen());
        let error = compiler.compile_module(&module).expect_err(parameter);
        assert!(error.to_string().contains("source argument evidence"), "{parameter}: {error}");
    }
}

#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

fn compile_argument(
    text: &str,
    unit: bool,
) -> verum_vbc::codegen::CodegenResult<verum_vbc::VbcModule> {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};

    let parsed = Parser::new(text)
        .parse_module()
        .expect("source argument syntax");
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("access"));
    canonical_drop::initialize(&mut compiler);
    if unit {
        compiler.collect_unit_declarations(&[&parsed])?;
        compiler.compile_unit_items(&[&parsed], ItemFailurePolicy::Strict)?;
        compiler.finalize_module_from_state()
    } else {
        compiler.compile_additional_module(&parsed)
    }
}

fn rejected(text: &str, operand: &str, generic: bool) {
    use verum_vbc::codegen::CodegenErrorKind;
    for unit in [false, true] {
        let error = compile_argument(text, unit)
            .err()
            .expect("shared argument accepted");
        match &error.kind {
            CodegenErrorKind::InvalidSourceSignature(reason) => {
                assert!(
                    reason.contains("mutable reference parameter requires a mutable source borrow"),
                    "{text}: {error}"
                );
            }
            CodegenErrorKind::TypeInference(reason) if generic => {
                assert!(
                    reason.contains("conflicting source argument evidence"),
                    "{text}: {error}"
                );
            }
            _ => panic!("unit={unit}: {text}: {error}"),
        }
        let span = error.span.expect("offending argument");
        let start = text.rfind(operand).unwrap();
        assert_eq!(
            (span.start as usize, span.end as usize),
            (start, start + operand.len()),
            "unit={unit}: {text}: {error}"
        );
    }
}

fn accepted(text: &str, expected: i64) {
    for unit in [false, true] {
        let module = compile_argument(text, unit)
            .unwrap_or_else(|error| panic!("unit={unit}: {text}: {error}"));
        source::check_both_images(module, "access.probe", expected);
    }
}

#[test]
fn a_generic_getter_cannot_upgrade_the_argument_of_a_concrete_or_generic_helper() {
    for (owner, init) in [
        (
            "type Holder<T> is { first:T };
          implement<T> Holder<T> {
              fn get(&self)->&T { &self.first }
              fn get_mut(&mut self)->&mut T { &mut self.first }
          }",
            "let mut h:Holder<&mut Packet> = Holder { first:&mut owner };",
        ),
        (
            "type Pair<A,B> is { first:A, second:B };
          implement<A,B> Pair<B,A> {
              fn get(&self)->&A { &self.second }
              fn get_mut(&mut self)->&mut A { &mut self.second }
          }",
            "let mut h:Pair<Packet,&mut Packet> = Pair { first:Packet {value:1}, second:&mut owner };",
        ),
    ] {
        let program = |function: &str, body: &str| {
            format!(
                r#"module access;
            type Packet is {{ value:Int }};
            {owner}
            {function}
            fn probe()->Int {{
                let mut owner=Packet {{value:7}};
                let seen={{ {init} {body} }};
                owner.value*10 + seen
            }}"#
            )
        };
        for (function, generic) in [
            (
                "fn project(input:&mut &mut Packet)->&mut Packet { &mut **input }",
                false,
            ),
            (
                "type Slot is &mut &mut Packet; fn project(input:Slot)->&mut Packet { &mut **input }",
                false,
            ),
            (
                "fn project<T>(input:&mut &mut T)->&mut T { &mut **input }",
                true,
            ),
        ] {
            let shared = "let copied=project(h.get()); copied.value=9; copied.value";
            rejected(&program(function, shared), "h.get()", generic);
            let exclusive = "let copied=project(&mut *h.get_mut()); copied.value=9; copied.value";
            accepted(&program(function, exclusive), 99);
        }
        let read = "fn read(input:&&mut Packet)->Int { (**input).value }";
        accepted(&program(read, "read(h.get())"), 77);
        accepted(&program(read, "read(h.get_mut())"), 77);
    }
}

#[test]
fn every_declared_reference_layer_retains_its_write_permission() {
    let nested = "module access; type Packet is {value:Int};
        fn change(input:&mut &mut Packet){(**input).value=9;}
        fn probe()->Int { let mut p=Packet{value:7};
            let mut held=&p; change(&mut held); p.value*11 }";
    rejected(nested, "&mut held", false);
    accepted(&nested.replace("held=&p", "held=&mut p"), 99);
    for callee in ["change", "alias"] {
        let text = format!(
            "module access; fn change(x:&mut Int){{ *x=9; }}
            fn probe()->Int {{ let alias=change; let mut v=7; {callee}(&v); v*11 }}"
        );
        rejected(&text, "&v", false);
        accepted(&text.replace("(&v)", "(&mut v)"), 99);
    }
}
