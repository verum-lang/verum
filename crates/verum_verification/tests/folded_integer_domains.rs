//! Never unroll a condition at which direct integer reflection changes the answer.
use verum_ast::{FileId, ItemKind};
use verum_fast_parser::FastParser;
use verum_smt::expr_to_smtlib::try_reflect_function;
use z3::{SatResult, Solver};

#[test]
fn the_concrete_fold_must_not_pick_the_opposite_symbolic_branch() {
    // Every guard is true with source integer operations. The last column
    // records whether that answer survives the symbolic encoding.
    for (guard, agrees) in [
        ("(-3 / 2) == -1", false),
        ("(-3 % 2) == -1", false),
        ("(-3 / -2) == 1", false),
        ("(-4 / 2) == -2", true),
        ("(-4 % 2) == 0", true),
        ("(3 / -2) == -1", true),
        ("(18446744073709551616i128 | 0i128) > 0i128", false),
        ("(9223372036854775808i128 ^ 0i128) > 0i128", false),
        ("(9223372036854775808i128 & -1i128) > 0i128", false),
        ("(18446744073709551617i128 & 1i128) == 1i128", true),
    ] {
        let source = format!(
            "fn direct(n: Int) -> Bool {{ {guard} }}
             fn once(n: Int) -> Int {{
                 let mut count = 0;
                 while count == 0 && {guard} {{ count = 1; }}
                 count
             }}"
        );
        let module = FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let ItemKind::Function(direct) = &module.items[0].kind else {
            panic!()
        };
        let ItemKind::Function(loop_fn) = &module.items[1].kind else {
            panic!()
        };
        let direct = try_reflect_function(direct).unwrap();
        let query = format!("(assert {})", direct.body_smtlib);
        let solver = Solver::new();
        solver.load_smtlib2(query.as_str()).unwrap();
        let symbolic = if agrees {
            SatResult::Sat
        } else {
            SatResult::Unsat
        };
        assert_eq!(solver.check(), symbolic, "{guard}");

        let folded = try_reflect_function(loop_fn);
        assert_eq!(
            folded.as_ref().map(|rf| rf.body_smtlib.as_str()),
            agrees.then_some("1"),
            "{guard}"
        );
    }
}

#[test]
fn undefined_and_overflowing_division_cannot_select_a_loop_path() {
    for term in [
        "(1 / 0)",
        "(1 % 0)",
        "((-170141183460469231731687303715884105727 - 1) / -1)",
        "((-170141183460469231731687303715884105727 - 1) % -1)",
    ] {
        let source = format!(
            "fn once(n: Int) -> Int {{
                let mut count = 0;
                while count == 0 && {term} == 0 {{ count = 1; }}
                count
            }}"
        );
        let module = FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let ItemKind::Function(loop_fn) = &module.items[0].kind else {
            panic!()
        };
        assert!(try_reflect_function(loop_fn).is_none(), "{term}");
    }
}
