//! A loop can lend an outer exclusive handle for each iteration, but cannot
//! transfer it repeatedly or erase a retained borrow at the back edge.
use verum_common::List;
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, TypeError};

fn inspect(source: &str, check: impl FnOnce(&[&TypeError])) {
    let module = Parser::new(source).parse_module().expect("valid loop");
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("sample");
    let mut body = List::new();
    let mut errors = checker.with_prepared_module(&module, |checker| {
        body = checker.check_prepared_module_bodies(&module);
    });
    errors.extend(body);
    errors.extend(checker.take_deferred_errors());
    let all: List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
    check(all.as_slice());
}

const RECORD: &str = "type Cell is { value:Int };
    type Holder<T> is { pair:&mut T };
    implement Cell { fn run(&mut self, again:Bool) {";
const ADDRESS: &str = "fn write(address:*mut UInt32) {}
    fn run(ptr:&mut UInt32, again:Bool) {";

#[test]
fn a_temporary_reborrow_preserves_the_original_handle() {
    for (head, body, holder) in [
        (
            RECORD,
            "while again { let h=Holder{pair:&mut *self}; }
                  self.value=1; }}",
            "self",
        ),
        (
            ADDRESS,
            "while again { write(&mut *ptr); } *ptr=9; }",
            "ptr",
        ),
    ] {
        let source = format!("{head} {body}");
        inspect(&source, |errors| {
            assert!(errors.is_empty(), "{source}: {errors:?}")
        });

        let moved = source.replacen("&mut *", "", 1);
        inspect(&moved, |errors| {
            let [TypeError::AffineValueInLoop { name, use_span, .. }] = errors else {
                panic!("{moved}: {errors:?}")
            };
            assert_eq!(name.as_str(), holder);
            let offset = source.find("&mut *").unwrap();
            assert_eq!(use_span.start as usize, offset);
            assert_eq!(use_span.end as usize, offset + holder.len());
        });
    }
}

#[test]
fn a_live_reborrow_blocks_an_overlapping_write_even_after_the_loop() {
    for (head, body, owner) in [
        (
            RECORD,
            "let mut spare=Cell{value:12};
                  let mut h=Holder{pair:&mut spare};
                  while again { h=Holder{pair:&mut *self}; }
                  self.value=1; h.pair.value=99; }}",
            "self",
        ),
        (
            ADDRESS,
            "while again {
                      let live=&mut *ptr; write(&mut *ptr); *live=1;
                   } }",
            "ptr",
        ),
    ] {
        let source = format!("{head} {body}");
        inspect(&source, |errors| {
            let [
                TypeError::BorrowConflict {
                    var,
                    existing_is_mut: true,
                    new_is_mut: true,
                    ..
                },
            ] = errors
            else {
                panic!("{source}: {errors:?}")
            };
            assert_eq!(var.as_str(), owner);
        });
    }
}
