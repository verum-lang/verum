use super::{CallableSource, PreparedCallableOwner, SourceFunction, TypeChecker};
use verum_ast::{FileId, cfg::TargetConfig};
use verum_common::{Shared, Text};
use verum_fast_parser::VerumParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry};

#[test]
fn only_an_exact_second_source_shares_the_filtered_dispatch_position() {
    let mut graph = ModuleRegistry::new();
    for name in ["core.prelude", "support"] {
        let id = graph.allocate_id();
        let file = FileId::new(id.as_u32());
        let empty = VerumParser::new().parse_module_str("", file).unwrap();
        graph.register(ModuleInfo::new(id, ModulePath::from_str(name), empty, file, Text::new()));
    }
    let parse = |text: &str| VerumParser::new().parse_module_str(text, FileId::new(50)).unwrap();
    for before in ["", r#"@cfg(target_os = "windows") const EXTRA:Int = 0;"#] {
        let text = format!(r#"mount support.*;
            {before}
            fn neighbour(n:Int)->Int {{ n + 1 }}
            public fn dispatch(n:Int)->Int {{ n + 2 }}
            @cfg(target_os = "windows") fn hidden(n:Int)->Int {{ n + 3 }}"#);
        let source = CallableSource::Lexical(Shared::new(parse(&text)));
        let original = source.module();
        let owner = Text::from("provider");
        let mut checker = Box::new(TypeChecker::with_minimal_context());
        checker.register_builtins();
        checker.set_cfg_target(TargetConfig::for_target("x86_64-unknown-linux-gnu"));
        checker.set_current_module_path(owner.clone());
        checker.set_module_registry_direct(graph.clone());
        let errors = checker.prepare_evidence_declarations(original, true);
        assert!(errors.is_empty(), "{errors:?}");
        let mut prepared = PreparedCallableOwner::new(checker, &owner, &source).unwrap();
        let item = original.items.len() - 2;
        let select = |source| SourceFunction { source, item, member: None };
        let mut budget = 0;
        let first = prepared.selected_function(&select(source.clone()), &mut budget).unwrap();
        assert_eq!(first.item, 3);
        assert_eq!(first.declaration().name.name.as_str(), "dispatch");

        let copy = select(CallableSource::Lexical(Shared::new(original.clone())));
        budget = original.items.len() - 1;
        assert!(prepared.selected_function(&copy, &mut budget).is_none());
        budget = original.items.len();
        let second = prepared.selected_function(&copy, &mut budget).unwrap();
        assert_eq!(second.identity(), first.identity());
        assert_eq!(budget, 0);
        assert_eq!(prepared.selected_function(&copy, &mut budget).unwrap().item, first.item);
        let hidden = SourceFunction { item: item + 1, ..copy };
        assert!(prepared.selected_function(&hidden, &mut budget).is_none());

        let registered = CallableSource::Registered(Shared::new(ModuleInfo::new(
            graph.allocate_id(), ModulePath::from_str("provider"), original.clone(),
            original.file_id, text.as_str().into(),
        )));
        let mut expanded = original.clone();
        verum_ast::prelude::inject_implicit_prelude_mount(&mut expanded);
        let lexical = CallableSource::Lexical(Shared::new(expanded));
        for (root, other, index) in [(&registered, &lexical, item + 1), (&lexical, &registered, item)] {
            let mut checker = Box::new(TypeChecker::with_minimal_context());
            checker.register_builtins();
            checker.set_cfg_target(TargetConfig::for_target("x86_64-unknown-linux-gnu"));
            checker.set_current_module_path(owner.clone());
            checker.set_module_registry_direct(graph.clone());
            let inject = verum_ast::prelude::implicit_prelude_path(root.module()).is_some();
            let errors = checker.prepare_evidence_declarations(root.module(), inject);
            assert!(errors.is_empty(), "{errors:?}");
            let mut paired = PreparedCallableOwner::new(checker, &owner, root).unwrap();
            let target = SourceFunction { source: (*other).clone(), item: index, member: None };
            budget = other.module().items.len();
            let mapped = paired.selected_function(&target, &mut budget).unwrap();
            assert_eq!(mapped.item, first.item);
            assert_eq!(mapped.declaration(), first.declaration());
            assert_eq!(budget, 0);
            assert_eq!(paired.selected_function(&target, &mut budget).unwrap().identity(), mapped.identity());
            for replacement in [("n + 3", "n + 4"), ("support", "another")] {
                let mut altered = parse(&text.replace(replacement.0, replacement.1));
                if index != item { verum_ast::prelude::inject_implicit_prelude_mount(&mut altered); }
                budget = altered.items.len();
                let wrong = SourceFunction { source: CallableSource::Lexical(Shared::new(altered)), item: index, member: None };
                assert!(paired.selected_function(&wrong, &mut budget).is_none());
            }
        }

        for (old, new) in [
            ("n + 1", "n + 4"), ("n + 2", "n + 5"), ("n + 3", "n + 6"), ("support", "another"),
        ] {
            let changed = parse(&text.replace(old, new));
            assert_eq!(changed.span, original.span);
            let candidate = select(CallableSource::Lexical(Shared::new(changed)));
            budget = original.items.len();
            assert!(prepared.selected_function(&candidate, &mut budget).is_none(), "{old}");
        }
    }
}
