use verum_llvm::{context::Context, targets::TargetData};

#[test]
fn a_snapshot_survives_replacement_and_destruction() {
    let initial = TargetData::create("e-p:64:64").get_data_layout();
    let replacement = TargetData::create("E-p:32:32-i64:64-n8:16:32").get_data_layout();
    let retained = {
        let context = Context::create();
        let module = context.create_module("layout");
        module.set_data_layout(&initial);
        let snapshot = module.get_data_layout();
        module.set_data_layout(&replacement);
        assert_eq!(module.get_data_layout(), replacement);
        module.set_data_layout(&module.get_data_layout());
        assert_eq!(module.get_data_layout(), replacement);
        snapshot
    };
    assert_eq!(retained, initial);
}

#[test]
fn linking_replaces_an_empty_layout_without_changing_the_old_snapshot() {
    let context = Context::create();
    let destination = context.create_module("destination");
    let source = context.create_module("source");
    let layout = TargetData::create("e-m:e-i64:64-n8:16:32:64").get_data_layout();
    source.set_data_layout(&layout);
    let old = destination.get_data_layout();
    assert!(old.as_str().to_bytes().is_empty());
    destination.link_in_module(source).unwrap();
    assert_eq!(destination.get_data_layout(), layout);
    assert!(old.as_str().to_bytes().is_empty());
    destination.verify().unwrap();
}
