#![cfg(feature = "cvc5")]

#[cfg(not(feature = "cvc5-ffi"))]
#[test]
fn unavailable_solver_does_not_simulate_a_result() {
    use verum_smt::cvc5_backend::{Cvc5Error, create_cvc5_backend, is_cvc5_available};
    assert!(!is_cvc5_available());
    assert!(matches!(
        create_cvc5_backend(),
        Err(Cvc5Error::NotAvailable(_))
    ));
}

#[cfg(feature = "cvc5-ffi")]
mod native {
    use verum_common::Text;
    use verum_smt::cvc5_backend::{Cvc5Backend, Cvc5Config, Cvc5Error, Cvc5Value, SatResult};

    fn solver() -> Cvc5Backend {
        Cvc5Backend::new(Cvc5Config::default()).unwrap()
    }

    #[test]
    fn native_logic_errors_survive_other_calls_and_never_become_a_verdict() {
        use verum_smt::cvc5_backend::SmtLogic;
        let mut s = Cvc5Backend::new(Cvc5Config {
            logic: SmtLogic::QF_LIA,
            ..Default::default()
        })
        .unwrap();
        let x = s.mk_const(&Text::from("x"), s.int_sort()).unwrap();
        let y = s.mk_const(&Text::from("y"), s.int_sort()).unwrap();
        let product = s.mk_mul(&[x, y]).unwrap();
        let bound = s.mk_int_val(41).unwrap();
        s.assert(&s.mk_gt(&product, &bound).unwrap()).unwrap();
        let error = s.check_sat().unwrap_err();
        assert!(s.get_model().is_err());
        assert!(s.get_unsat_core().is_err());
        assert!(s.check_sat().is_err());
        assert!(s.push().is_err());
        let mut clean = solver();
        assert_eq!(clean.check_sat().unwrap(), SatResult::Sat);
        assert!(matches!(error, Cvc5Error::Native {
            operation: "cvc5_check_sat",
            ref message,
        } if message.contains("linear")));
    }

    #[test]
    fn results_models_and_scopes_follow_the_last_live_query() {
        let mut s = solver();
        let x = s.mk_const(&Text::from("x"), s.int_sort()).unwrap();
        let v = s.mk_int_val(41).unwrap();
        let eq = s.mk_eq(&x, &v).unwrap();
        s.assert(&eq).unwrap();
        assert!(s.get_model().is_err());
        assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
        assert!(s.get_unsat_core().is_err());
        let model = s.get_model().unwrap();
        assert!(matches!(
            model.get_value(&Text::from("x")),
            Ok(Cvc5Value::Int(41))
        ));
        assert!(model.get_value(&Text::from("unknown")).is_err());
        let opposite = s.mk_not(&eq).unwrap();
        s.push().unwrap();
        assert!(model.eval(&x).is_err());
        s.assert(&opposite).unwrap();
        assert_eq!(s.check_sat().unwrap(), SatResult::Unsat);
        assert!(!s.get_unsat_core().unwrap().is_empty());
        assert!(!s.get_proof().unwrap().unwrap().is_empty());
        assert!(s.get_model().is_err());
        s.pop(1).unwrap();
        assert_eq!(s.check_sat_assuming(&[opposite]).unwrap(), SatResult::Unsat);
        assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
        assert!(matches!(s.pop(1), Err(Cvc5Error::StackUnderflow)));
        let model = s.get_model().unwrap();
        drop(s);
        assert!(model.eval(&x).is_err());
    }

    #[test]
    fn reject_bad_inputs_before_entering_the_c_api() {
        let mut s = solver();
        let other = solver();
        let foreign = other.mk_bool_val(true).unwrap();
        let t = s.mk_int_val(3).unwrap();
        let b = s.mk_bool_val(true).unwrap();
        assert!(s.assert(&foreign).is_err());
        assert!(s.assert(&t).is_err());
        assert!(s.mk_eq(&b, &t).is_err());
        assert!(s.mk_add(&[t.clone(), b.clone()]).is_err());
        assert!(s.mk_and(&[]).is_err());
        assert!(s.mk_real_val(1, 0).is_err());
        assert!(s.bv_sort(0).is_err());
        assert!(s.array_sort(s.bool_sort(), other.int_sort()).is_err());
        assert!(s.mk_const(&Text::from("bad\0name"), s.bool_sort()).is_err());
        assert!(s.mk_forall(&[t], &b).is_err());
        assert_eq!(s.get_stats().total_assertions, 0);
        assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
        assert_eq!(s.get_stats().unknown_count, 0);
    }

    #[test]
    fn binders_and_arrays_use_their_true_sorts() {
        let mut s = solver();
        let x = s.mk_const(&Text::from("x"), s.bool_sort()).unwrap();
        let p = s.mk_exists(std::slice::from_ref(&x), &x).unwrap();
        let q = s.mk_forall(std::slice::from_ref(&x), &x).unwrap();
        s.assert(&p).unwrap();
        s.assert(&s.mk_not(&q).unwrap()).unwrap();
        let arr = s.array_sort(s.int_sort(), s.bool_sort()).unwrap();
        let a = s.mk_const(&Text::from("a"), arr).unwrap();
        let i = s.mk_int_val(-2).unwrap();
        let b = s.mk_bool_val(true).unwrap();
        let updated = s.mk_array_store(&a, &i, &b).unwrap();
        let read = s.mk_array_select(&updated, &i).unwrap();
        assert_eq!(s.check_sat().unwrap(), SatResult::Sat);
        assert_eq!(
            s.check_sat_assuming(&[s.mk_not(&read).unwrap()]).unwrap(),
            SatResult::Unsat
        );
    }

    #[test]
    fn independent_switcher_calls_cannot_inherit_unsat() {
        use verum_ast::{Expr, Span, literal::Literal};
        use verum_common::List;
        use verum_smt::backend_switcher::{
            BackendChoice, SmtBackendSwitcher, SolveResult, SwitcherConfig,
        };
        let mut switcher = SmtBackendSwitcher::new(SwitcherConfig {
            default_backend: BackendChoice::Cvc5,
            ..Default::default()
        });
        let query = |b| -> List<_> {
            [Expr::literal(Literal::bool(b, Span::default()))]
                .into_iter()
                .collect()
        };
        assert!(matches!(
            switcher.solve(&query(false)),
            SolveResult::Unsat { .. }
        ));
        assert!(matches!(
            switcher.solve(&query(true)),
            SolveResult::Sat { .. }
        ));
    }
}
