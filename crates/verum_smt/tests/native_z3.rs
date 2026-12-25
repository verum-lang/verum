//! The wrapper crate version does not identify the linked native solver.
use verum_smt::advanced_model::{create_extractor, quick_extract_constants};
use z3::{SatResult, Solver, ast::Bool};

#[test]
fn linked_solver_is_the_pinned_release() {
    let (mut major, mut minor, mut build, mut revision) = (0, 0, 0, 0);
    // SAFETY: four distinct writable u32s are live for the call.
    unsafe { z3_sys::Z3_get_version(&mut major, &mut minor, &mut build, &mut revision) };
    assert_eq!((major, minor, build, revision), (5, 5, 0, 0));
}

#[test]
fn boolean_constants_retain_their_sort_and_missing_names_stay_missing() {
    let solver = Solver::new();
    let flag = Bool::new_const("flag");
    solver.assert(&flag);
    assert_eq!(solver.check(), SatResult::Sat);
    let model = solver.get_model().unwrap();
    let constants = quick_extract_constants(&model);
    assert_eq!(constants.values().next().unwrap().as_str(), "true");
    let extractor = create_extractor(model);
    assert_eq!(extractor.get_constant("flag").unwrap().as_str(), "true");
    assert!(extractor.extract_constant_model("undeclared").is_none());
    solver.assert(flag.not());
    assert_eq!(solver.check(), SatResult::Unsat);
}

#[test]
fn complete_function_keeps_the_solver_default() {
    use verum_smt::advanced_model::{FunctionInterpretation, quick_extract_functions};
    use z3::{FuncDecl, Sort, ast::Int};
    let solver = Solver::new();
    let f = FuncDecl::new("complete", &[&Sort::int()], &Sort::int());
    solver.assert(f.apply(&[&Int::from_i64(2)]).as_int().unwrap().eq(17));
    assert_eq!(solver.check(), SatResult::Sat);
    let model = solver.get_model().unwrap();
    let interp = FunctionInterpretation::new(model.get_func_interp(&f).unwrap());
    assert!(interp.is_constant_function());
    assert_eq!(
        interp.else_value().unwrap().as_int().unwrap().as_i64(),
        Some(17)
    );
    let quick = quick_extract_functions(&model);
    let full = create_extractor(model).extract_function_model(&f).unwrap();
    assert_eq!(
        quick.values().next().unwrap().default_value,
        full.default_value
    );
    assert_eq!(full.default_value.unwrap().as_str(), "17");
}
