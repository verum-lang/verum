//! Regression tests for `T1490`: cloning an iterator or record held in a
//! generic field (including through `&mut self`) must invoke the concrete
//! record's `Clone.clone` body (or `value_copy` when no custom body exists)
//! instead of shallow-aliasing nested heap pointers.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, VbcCodegen},
    interpreter::Interpreter,
};

fn compile_and_run(source: &str, entry: &str, run_protocol_dispatch: bool) -> i64 {
    let ast = Parser::new(source)
        .parse_module()
        .expect("grammar-valid Verum source");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("t1490"));
    let mut module: VbcModule = codegen.compile_module(&ast).expect("VBC codegen");
    if run_protocol_dispatch {
        module.resolve_protocol_dispatch();
    }
    let id = module
        .find_function_by_name(entry)
        .or_else(|| module.find_function_by_name(&format!("t1490.{entry}")))
        .unwrap_or_else(|| panic!("entry `{entry}` not found"));
    Interpreter::new(Arc::new(module))
        .execute_function(id)
        .expect("Tier-0 execution")
        .as_i64()
}

const BASE_TYPES: &str = r#"
type Maybe<T> is None | Some(T);

type Clone is protocol {
    fn clone(&self) -> Self;
};

type Iterator is protocol {
    type Item;
    fn next(&mut self) -> Maybe<Self.Item>;
};

type SeqIter is { cur: Int, end: Int };

implement Iterator for SeqIter {
    type Item = Int;
    fn next(&mut self) -> Maybe<Int> {
        if self.cur <= self.end {
            let v = self.cur;
            self.cur = self.cur + 1;
            Maybe.Some(v)
        } else {
            Maybe.None
        }
    }
}

implement Clone for SeqIter {
    fn clone(&self) -> SeqIter {
        SeqIter { cur: self.cur, end: self.end }
    }
}

type Wrap<I> is { iter: I, bias: Int };

implement<I: Iterator<Item = Int>> Iterator for Wrap<I> {
    type Item = Int;
    fn next(&mut self) -> Maybe<Int> {
        match self.iter.next() {
            Maybe.Some(v) => Maybe.Some(v + self.bias),
            Maybe.None => Maybe.None,
        }
    }
}

implement<I: Clone> Clone for Wrap<I> {
    fn clone(&self) -> Wrap<I> {
        Wrap { iter: self.iter.clone(), bias: self.bias }
    }
}

type MyCycle<I: Clone> is { orig: I, iter: I };

implement<I: Iterator<Item = Int> + Clone> Iterator for MyCycle<I> {
    type Item = Int;
    fn next(&mut self) -> Maybe<Int> {
        match self.iter.next() {
            Maybe.None => {
                self.iter = self.orig.clone();
                self.iter.next()
            }
            x => x,
        }
    }
}

fn drain_count<I: Iterator<Item = Int>>(mut it: I) -> Int {
    let mut n = 0;
    loop {
        match it.next() {
            Maybe.Some(_) => { n = n + 1; }
            Maybe.None => { break; }
        }
    }
    n
}
"#;

#[test]
fn my_cycle_yields_seven_elements_across_three_rounds() {
    let source = format!(
        r#"
{BASE_TYPES}

fn probe() -> Int {{
    let base = Wrap {{ iter: SeqIter {{ cur: 1, end: 3 }}, bias: 0 }};
    let mut cyc = MyCycle {{ orig: base.clone(), iter: base }};
    let mut acc = 0;
    let mut i = 0;
    while i < 7 {{
        match cyc.next() {{
            Maybe.Some(v) => {{ acc = acc * 10 + v; }}
            Maybe.None => {{ acc = acc * 10 + 9; }}
        }}
        i = i + 1;
    }}
    acc
}}
"#
    );
    // Must yield [1, 2, 3, 1, 2, 3, 1] -> 1231231 (NOT 1231239 after two rounds).
    assert_eq!(compile_and_run(&source, "probe", true), 1231231);
    assert_eq!(compile_and_run(&source, "probe", false), 1231231);
}

#[test]
fn generic_field_clone_does_not_alias_source_field_and_local_control_holds() {
    let source = format!(
        r#"
{BASE_TYPES}

type Holder<I: Clone> is {{ it: I }};

fn probe() -> Int {{
    // Local control: cloning a local adapter yields an independent copy.
    let a = Wrap {{ iter: SeqIter {{ cur: 1, end: 3 }}, bias: 0 }};
    let ac = a.clone();
    let local_c = drain_count(ac);
    let local_a = drain_count(a);

    // Generic field receiver: draining the clone must leave the field intact.
    let w = Holder {{ it: Wrap {{ iter: SeqIter {{ cur: 1, end: 3 }}, bias: 0 }} }};
    let wc = w.it.clone();
    let field_c = drain_count(wc);
    let field_w = drain_count(w.it);

    local_c * 1000 + local_a * 100 + field_c * 10 + field_w
}}
"#
    );
    assert_eq!(compile_and_run(&source, "probe", true), 3333);
    assert_eq!(compile_and_run(&source, "probe", false), 3333);
}

#[test]
fn generic_field_clone_invokes_custom_clone_body_and_isolates_records() {
    let source = r#"
type Clone is protocol {
    fn clone(&self) -> Self;
};

type Tagged is { val: Int, clones: Int };

implement Clone for Tagged {
    fn clone(&self) -> Tagged {
        Tagged { val: self.val, clones: self.clones + 1 }
    }
}

type Counter is { n: Int };

implement Clone for Counter {
    fn clone(&self) -> Counter {
        Counter { n: self.n }
    }
}

implement Counter {
    fn bump(&mut self) {
        self.n = self.n + 1;
    }
}

type Boxed<T: Clone> is { item: T };

implement<T: Clone> Boxed<T> {
    fn duplicate(&mut self) -> T {
        self.item.clone()
    }
}

fn probe() -> Int {
    // Custom Clone on a heap record held in a generic field must run the
    // declared Clone.clone body (incrementing `clones` from 0 to 1) while
    // leaving the source field untouched (`clones == 0`).
    let mut b = Boxed { item: Tagged { val: 42, clones: 0 } };
    let c1 = b.item.clone();
    let c2 = b.duplicate();

    // Heap record cloned through `&mut self` generic field must not alias
    // the source field's heap object when mutated.
    let mut cb = Boxed { item: Counter { n: 5 } };
    let mut cc = cb.duplicate();
    cc.bump();

    b.item.clones * 10000 + c1.clones * 1000 + c2.clones * 100 + cc.n * 10 + cb.item.n
}
"#;
    // b.item.clones=0, c1.clones=1, c2.clones=1, cc.n=6, cb.item.n=5 -> 01165 = 1165
    assert_eq!(compile_and_run(source, "probe", true), 1165);
    assert_eq!(compile_and_run(source, "probe", false), 1165);
}
