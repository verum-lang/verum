//! Isolated executable because Z3 model.partial is a process-wide parameter.
use verum_smt::advanced_model::{
    FunctionInterpretation, create_extractor, quick_extract_functions,
};
use z3::{FuncDecl, SatResult, Solver, Sort, ast::Int, set_global_param};

#[test]
fn uncovered_arguments_stay_unassigned() {
    set_global_param("model.partial", "true");
    let solver = Solver::new();
    let f = FuncDecl::new("partial", &[&Sort::int()], &Sort::int());
    for (input, output) in [(3, 17), (5, 29)] {
        solver.assert(
            f.apply(&[&Int::from_i64(input)])
                .as_int()
                .unwrap()
                .eq(output),
        );
    }
    assert_eq!(solver.check(), SatResult::Sat);
    let model = solver.get_model().unwrap();
    let interp = FunctionInterpretation::new(model.get_func_interp(&f).unwrap());
    assert!(interp.else_value().is_none());
    assert!(!interp.is_constant_function());
    let quick = quick_extract_functions(&model);
    let full = create_extractor(model).extract_function_model(&f).unwrap();
    assert_eq!(full.num_entries(), 2);
    assert!(full.default_value.is_none());
    assert!(quick.values().next().unwrap().default_value.is_none());
    assert!(!full.to_string().contains("else ->"));
}
