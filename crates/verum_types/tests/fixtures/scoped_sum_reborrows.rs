use super::{declaration, registered_errors};

const POCKET: &str = "
    public type Pocket<T> is Empty | Held(T) | Pair(T, T);
    implement<T> Pocket<T> {
        public fn lend(&mut self) -> Pocket<&mut T> {
            match self {
                Pocket.Empty => Pocket.Empty,
                Pocket.Held(ref mut a) => Pocket.Held(a),
                Pocket.Pair(ref mut a, ref mut b) => Pocket.Pair(a, b),
            }
        }
    }";

#[test]
fn borrowing_sum_fields_preserves_the_receiver_and_lends_its_storage() {
    let prefix = "mount provider.Pocket; mount core.base.memory.drop; type Vault<T> is { root: Pocket<T> };";
    let retire = declaration(include_str!("../../../../core/base/memory.vr"), "drop");
    for (client, error) in [
        ("implement<T> Vault<T> { fn inspect(@noescape &mut self)->Int {
             let borrowed = self.root.lend(); drop(borrowed); 73
         } }", None),
        ("implement<T> Vault<T> { fn expose(@noescape &mut self)->Pocket<&mut T> {
             self.root.lend()
         } }", Some("`self` does not live long enough")),
        ("fn escaped()->Pocket<&mut Int> {
             let mut local = Vault {root: Pocket.Held(73)}; local.root.lend()
         }", Some("`local` does not live long enough")),
        ("fn overlapping(v:&mut Vault<Int>)->Int {
             let first = v.root.lend(); let second = v.root.lend();
             drop(first); drop(second); 73
         }", Some("cannot borrow `v`")),
    ] {
        let diagnostics = registered_errors([
            ("core.base.memory", retire.into()),
            ("provider", POCKET.into()),
            ("consumer", format!("{prefix} {client}").into()),
        ]);
        if let Some(error) = error {
            assert!(diagnostics.iter().any(|message| message.contains(error)), "{client}: {diagnostics:?}");
        } else {
            assert!(diagnostics.is_empty(), "{diagnostics:?}");
        }
    }
}

#[test]
fn mutating_and_foreign_calls_do_not_prove_a_sum_reborrow() {
    let client = "mount provider.Pocket;
        type Vault<T> is { root: Pocket<T> };
        implement<T> Vault<T> { fn inspect(@noescape &mut self)->Int {
            let borrowed = self.root.lend(); 73
        } }";
    for (extra, body) in [
        ("fn Held<T>(v:&mut T)->Pocket<&mut T>;",
         "match self { Pocket.Held(ref mut val)=>Held(val), Pocket.Empty=>Pocket.Empty, }"),
        ("fn emit<T>(v:&mut T)->Pocket<&mut T>;",
         "match self { Pocket.Held(ref mut val)=>emit(val), Pocket.Empty=>Pocket.Empty, }"),
        ("", "*self = Pocket.Empty; Pocket.Empty"),
    ] {
        let provider = format!("public type Pocket<T> is Empty | Held(T); {extra}
            implement<T> Pocket<T> {{ public fn lend(&mut self)->Pocket<&mut T> {{ {body} }} }}");
        let diagnostics = registered_errors([("provider", provider.into()), ("consumer", client.into())]);
        assert!(diagnostics.iter().any(|message| message.contains("`self` does not live long enough")), "{body}: {diagnostics:?}");
    }
}
