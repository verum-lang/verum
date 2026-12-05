use super::{consumer_errors_in, produce, publish};
use verum_common::Text;

const PROVIDER: &str = "module archive.equalities;
    public pure fn forward(left:Int,right:Int)->Int{left-right}
    public pure fn backward(left:Int,right:Int)->Int{right-left}
    public fn unsigned(left:Int,right:Int)->Int{left-right}
    pure fn hidden(left:Int,right:Int)->Int{left-right}
    public pure fn identity<T>(value:T)->T{value}
    public type Family is protocol {pure fn at(x:Int)->Type;};";

#[test]
fn public_named_calls_in_indices_retain_the_selected_declaration_and_arguments() {
    for interface in [false, true] {
        let module = produce(PROVIDER, interface);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let received = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&received).unwrap();
        let forward = metadata
            .functions
            .get(&Text::from("archive.equalities.forward"))
            .unwrap();
        let selected = forward.source_signature.as_ref().unwrap();
        assert!(forward.is_public && selected.is_pure);
        assert_eq!(selected.name.as_str(), "forward");
        assert!(selected.body.is_none());
        for eager in [false, true] {
            for (input, output, ok) in [
                ("selected(a,b)", "selected(a,b)", true),
                ("selected(a,b)", "archive.equalities.forward(a,b)", true),
                (
                    "archive.equalities.forward(a,b)",
                    "archive.equalities.forward(a,b)",
                    true,
                ),
                ("selected(a,b)", "archive.equalities.backward(a,b)", false),
                ("selected(a,b)", "selected(b,a)", false),
                (
                    "archive.equalities.unsigned(a,b)",
                    "archive.equalities.unsigned(a,b)",
                    false,
                ),
                (
                    "archive.equalities.hidden(a,b)",
                    "archive.equalities.hidden(a,b)",
                    false,
                ),
                ("selected_id(a)", "selected_id<Int>(a)", true),
                ("selected_id(a)", "selected_id<Int>(b)", false),
                ("selected_id<Bool>(a)", "selected_id<Bool>(a)", false),
                ("selected(a,true)", "selected(a,true)", false),
            ] {
                let client = format!(
                    "mount archive.equalities.{{forward as selected,identity as selected_id}}; fn test<C:archive.equalities.Family>(a:Int,b:Int,p:C.at({input}))->C.at({output}){{p}}"
                );
                let failures = consumer_errors_in("archive.equalities", &metadata, &client, eager);
                assert_eq!(
                    failures.is_empty(),
                    ok,
                    "{interface}, {eager}, {client}, {failures:?}"
                );
            }
        }
    }
}
