//! A named resource moves into its list exactly once.
#![cfg(feature = "codegen")]

#[path = "fixtures/declared_list.rs"]
mod declared_list;

#[test]
fn a_list_literal_and_push_take_the_named_owner_exactly_once() {
    let client = r#"
        module list_literal_ownership;
        mount core.collections.list.List;
        mount core.base.protocols.Drop;
        static mut DROPS: Int = 0;
        type affine Ticket is { weight: Int };
        implement Drop for Ticket {
            fn drop(&mut self) { unsafe { DROPS = DROPS + self.weight; } }
        }
        fn wrap(owner: Ticket) -> List<Ticket> { [owner] }
        fn probe() -> Int {
            let first = Ticket { weight: 3 };
            let mut literal = wrap(first);
            let second = Ticket { weight: 11 };
            let mut pushed: List<Ticket> = List.new();
            pushed.push(second);
            assert(literal[0].weight == 3 && pushed[0].weight == 11);
            assert(unsafe { DROPS == 0 });
            literal.clear();
            assert(unsafe { DROPS == 3 });
            pushed.clear();
            assert(unsafe { DROPS == 14 });
            73
        }
    "#;
    let compiled = declared_list::compile_consumer(client);
    for module in declared_list::source_and_wire(compiled) {
        let entry = module.find_function_by_name("list_literal_ownership.probe").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}
