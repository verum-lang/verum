use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_types::TypeChecker;

const PROTOCOLS: &str = r#"
    type Outcome<T> is Absent | Present(T);
    type Scratch is { value: Int };
    type Worker is protocol {
        type Item;
        fn read(&mut self, scratch: &mut Scratch) -> Outcome<Self.Item>;
    };
    type Frame<W> is { external: &mut W, scratch: Scratch };
    type Driver is protocol {
        type Item;
        fn poll_inner(&mut self) -> Outcome<Self.Item>;
        fn finish(mut self) -> Outcome<Self.Item> { self.poll_inner() }
    };
    implement<W: Worker> Driver for Frame<W> {
        type Item = W.Item;
        fn poll_inner(&mut self) -> Outcome<W.Item> {
            (*self.external).read(&mut self.scratch)
        }
    }
"#;

fn errors(source: &str) -> List<Text> {
    let source = format!("module check.projected_call; {PROTOCOLS} {source}");
    let ast = FastParser::new()
        .parse_module_str(&source, FileId::new(1))
        .unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_current_module_path("check.projected_call");
    checker.register_primitives();
    let mut errors = checker.prepare_module_declarations(&ast);
    checker.with_module_declarations(&ast, |checker| {
        for item in &ast.items {
            if let Err(error) = checker.check_item(item) {
                errors.push(error);
            }
        }
    });
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| error.to_string().into())
        .collect()
}

fn check(field: &str, item: &str, body: &str, allowed: bool) {
    let source = format!(
        "type Chosen is {{ field: {field} }};
        implement Worker for Chosen {{ type Item = {item};
            fn read(&mut self, scratch: &mut Scratch) -> Outcome<{item}> {{ {body} }}
        }}
        fn read_live(input: &mut Chosen) -> Outcome<{item}> {{
            let frame = Frame {{ external: input, scratch: Scratch {{ value: 3 }} }};
            frame.finish()
        }}"
    );
    let diagnostics = errors(&source);
    if allowed {
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    } else {
        assert!(
            diagnostics
                .iter()
                .any(|message| message.contains("long enough")
                    || message.contains("borrowed member can return a loan")),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn a_selected_reborrow_can_return_a_scalar_or_a_preexisting_shared_reference() {
    check("Int", "Int", "Outcome.Present(self.field)", true);
    check("&Int", "&Int", "Outcome.Present(self.field)", true);
}

#[test]
fn a_scoped_operand_cannot_be_returned_or_stored_in_the_external_worker() {
    check("Int", "&Scratch", "Outcome.Present(scratch)", false);
    check(
        "Outcome<&Scratch>",
        "Int",
        "self.field = Outcome.Present(scratch); Outcome.Absent",
        false,
    );
}

#[test]
fn a_preexisting_shared_reference_still_cannot_outlive_its_original_owner() {
    let diagnostics = errors(
        r#"
        type Chosen is { value: &Int };
        implement Worker for Chosen {
            type Item = &Int;
            fn read(&mut self, scratch: &mut Scratch) -> Outcome<&Int> { Outcome.Present(self.value) }
        }
        fn run(input: &mut Chosen) -> Outcome<&Int> {
            let frame: Frame<Chosen> = Frame { external: input, scratch: Scratch { value: 3 } };
            frame.finish()
        }
        fn escape() -> Outcome<&Int> {
            let short = 73;
            let mut worker: Chosen = Chosen { value: &short };
            run(&mut worker)
        }
    "#,
    );
    assert!(
        diagnostics
            .iter()
            .any(|message| message.contains("long enough")),
        "{diagnostics:?}"
    );
}
