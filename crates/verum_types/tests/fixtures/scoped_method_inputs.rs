use super::registered_errors;

const CHOOSER: &str = "
    type Holder<T> is { value:T };
    implement<T> Holder<T> {
        fn choose(@noescape &mut self, @noescape other:&Holder<T>, second:Bool) -> T {
            if second { other.value } else { self.value }
        }
    }";

#[test]
fn scoped_method_results_outlive_another_reborrow_of_the_receiver() {
    let source = format!("{CHOOSER}
        fn twice<T>(slot:&mut Holder<T>, other:&Holder<T>)->T {{
            let first:T=slot.choose(other,false);
            drop(slot.choose(other,true));
            first
        }}
        fn select(left:&Int,right:&Int,flag:Bool)->&Int {{
            let mut slot=Holder{{value:left}}; let other=Holder{{value:right}};
            slot.choose(&other,flag)
        }}");
    let errors = registered_errors([("consumer", source.into())]);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn either_scoped_input_can_supply_a_loan_to_the_result() {
    for (receiver, other, choice) in [("&short", "outside", "false"), ("outside", "&short", "true")] {
        let source = format!("{CHOOSER}
            fn bad(outside:&Int)->&Int {{
                let short=73; let mut slot=Holder{{value:{receiver}}}; let other=Holder{{value:{other}}};
                slot.choose(&other,{choice})
            }}");
        let errors = registered_errors([("consumer", source.into())]);
        assert!(errors.iter().any(|message| message.contains("`short` does not live long enough")), "{errors:?}");
    }
}
