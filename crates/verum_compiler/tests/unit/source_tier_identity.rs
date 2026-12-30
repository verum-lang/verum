//! The actual VBC consumer must prove the same immediate use as the CFG.
use super::{
    CfgConstructor, CodegenConfig, TierAnalysisConfig, TierContext, VbcCodegen,
    analyze_source_tiers,
};
use std::sync::Arc;
use verum_ast::{FileId, Module};
use verum_cbgr::analysis::CfgBuilder;
use verum_vbc::{Instruction, bytecode::decode_instructions, interpreter::Interpreter};

const SOURCE: &str = "module app; fn main() -> Int { let n: Int = 42; *&n } fn aux() -> Int { 7 }";

fn parse(text: &str, file: FileId) -> Module {
    verum_fast_parser::VerumParser::new()
        .parse_module_str(text, file)
        .unwrap()
}

fn emit(
    module: &Module,
    context: TierContext,
    mutable: bool,
    checked: bool,
) -> verum_common::List<u8> {
    let mut generator = VbcCodegen::with_config(CodegenConfig::new("app"));
    generator.set_tier_context(context);
    let program = generator.compile_module(module).unwrap();
    let id = program.find_function_by_name("app.main").unwrap();
    let main = program.get_function(id).unwrap();
    let start = main.bytecode_offset as usize;
    let body = &program.bytecode[start..start + main.bytecode_length as usize];
    let ops = decode_instructions(body).unwrap();
    let reference =
        ops.iter()
            .find_map(|op| match (mutable, op) {
                (false, Instruction::Ref { dst, .. })
                | (true, Instruction::RefLocal { dst, .. }) => Some(*dst),
                _ => None,
            })
            .expect("the producer must keep its original grant and storage");
    assert!(
        ops.iter()
            .any(|op| matches!(op, Instruction::Deref { ref_reg, .. } if *ref_reg == reference))
    );
    assert_eq!(
        ops.iter()
            .any(|op| matches!(op, Instruction::ChkRef { ref_reg } if *ref_reg == reference)),
        checked,
        "{ops:?}"
    );
    let bytes = program.bytecode.clone();
    let mut vm = Interpreter::try_new_validated(Arc::new(program)).unwrap();
    assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(42));
    bytes.into()
}

#[test]
fn direct_borrow_and_read_share_one_definition_in_both_schedules() {
    let source = parse(SOURCE, FileId::new(8));
    let graph = CfgConstructor::from_module(&source);
    let main = graph.functions.values().find(|f| f.name == "main").unwrap();
    let entry = main.cfg.blocks.get(&main.cfg.entry).unwrap();
    let definition = &entry.definitions[0];
    let usage = &entry.uses[0];
    assert_eq!(definition.reference, usage.reference);
    assert_ne!(definition.span, usage.span);
    let config = TierAnalysisConfig::minimal();
    let serial = emit(
        &source,
        analyze_source_tiers(&source, &config, false),
        false,
        false,
    );
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(2)
        .build()
        .unwrap();
    let parallel = pool.install(|| analyze_source_tiers(&source, &config, true));
    assert_eq!(serial, emit(&source, parallel, false, false));
}

#[test]
fn equal_offsets_and_ambiguous_producers_cannot_remove_a_check() {
    let config = TierAnalysisConfig::minimal();
    let original = parse(SOURCE, FileId::new(8));
    let evidence = analyze_source_tiers(&original, &config, false);
    emit(&parse(SOURCE, FileId::new(9)), evidence, false, true);
    let generated = parse(SOURCE, FileId::dummy());
    emit(
        &generated,
        analyze_source_tiers(&generated, &config, false),
        false,
        true,
    );
    for file in [FileId::new(8), FileId::new(9)] {
        let mut both = original.clone();
        let duplicate = parse(&SOURCE.replace("main", "peer"), file);
        let peer = duplicate.items.iter().find(|item| {
            matches!(&item.kind, verum_ast::decl::ItemKind::Function(f) if f.name.name.as_str() == "peer")
        }).unwrap();
        both.items.push(peer.clone());
        emit(
            &both,
            analyze_source_tiers(&both, &config, true),
            false,
            true,
        );
    }
}

#[test]
fn untracked_parentheses_and_method_bodies_cannot_share_a_read_proof() {
    use verum_ast::decl::{FunctionBody, ImplItemKind, ItemKind};
    use verum_ast::expr::{Expr, ExprKind};

    let file = FileId::new(8);
    let original = parse(SOURCE, file);
    let body = original.items.iter().find_map(|item| match &item.kind {
        ItemKind::Function(f) if f.name.name.as_str() == "main" => f.body.clone(),
        _ => None,
    }).unwrap();
    for method in [false, true] {
        let mut module = original.clone();
        let mut extra = parse(if method {
            "type Marker is (); implement Marker { fn peer() -> Int { 0 } }"
        } else {
            "fn peer() -> Int { 0 }"
        }, file);
        let peer = match &mut extra.items.last_mut().unwrap().kind {
            ItemKind::Function(peer) => peer,
            ItemKind::Impl(block) => {
                let ImplItemKind::Function(peer) = &mut block.items[0].kind else { panic!() };
                peer
            }
            _ => panic!(),
        };
        peer.body = Some(body.clone());
        if !method {
            let Some(FunctionBody::Block(block)) = &mut peer.body else { panic!() };
            let read = block.expr.as_mut().unwrap();
            **read = Expr::new(ExprKind::Paren(read.clone()), read.span);
        }
        module.items.extend(extra.items);
        for parallel in [false, true] {
            let tiers = analyze_source_tiers(&module, &TierAnalysisConfig::minimal(), parallel);
            emit(&module, tiers, false, true);
        }
    }
}

#[test]
fn a_packed_tier_or_mutable_grant_does_not_prove_a_direct_read() {
    let file = FileId::new(8);
    let source = parse(SOURCE, file);
    let config = TierAnalysisConfig::minimal();
    let evidence = analyze_source_tiers(&source, &config, false);
    let offsets = TierContext::with_decisions(evidence.iter_decisions().collect());
    emit(&source, offsets, false, true);
    let mutable = parse(
        "module app; fn main() -> Int { let mut n: Int = 42; *&mut n }",
        file,
    );
    emit(
        &mutable,
        analyze_source_tiers(&mutable, &config, false),
        true,
        true,
    );
}

#[test]
fn repeated_ranges_allocate_distinct_ids_until_reset() {
    let mut builder = CfgBuilder::new();
    let span = (7, 12);
    let a = builder.new_ref_id_with_span(span);
    let b = builder.new_ref_id_with_span(span);
    let c = builder.new_ref_id_with_span(span);
    assert!(a != b && b != c && a != c);
    assert_eq!(builder.get_ref_for_span(span), None);
    let mut result = verum_cbgr::tier_analysis::TierAnalysisResult::empty();
    for id in [a, b, c] {
        assert_eq!(builder.get_span_for_ref(id), Some(span));
        result.ref_to_span.insert(id, span);
    }
    assert!(result.get_tier_by_span(span).is_none());
    builder.reset();
    let fresh = builder.new_ref_id_with_span(span);
    assert_eq!(builder.get_ref_for_span(span), Some(fresh));
}
