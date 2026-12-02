//! The public staged client calls the checked ToTokens implementation on compiler-owned AST values.
use std::sync::Arc;
use verum_ast::{Expr, FileId, Literal, Span, expr::ExprKind};
use verum_common::{List, Text};
use verum_compiler::{
    meta::{ConstValue, MetaContext, MetaRegistry},
    phases::meta_registry_phase::MetaRegistryPhase,
    quote::{ToTokens, TokenStream},
};
use verum_fast_parser::{FastParser, RecursiveParser};
use verum_lexer::{Lexer, Token, TokenKind};

const CONTEXTS: &str = include_str!("../../../core/meta/contexts.vr");
const CLIENT: &str = include_str!("fixtures/staged_ast_emitters.vr");

fn syntax_modules() -> Arc<MetaRegistry> {
    let parser = FastParser::new();
    let contexts = parser.parse_module_str(CONTEXTS, FileId::new(1)).unwrap();
    let caller = parser.parse_module_str(CLIENT, FileId::new(2)).unwrap();
    let mut registry = MetaRegistryPhase::new();
    registry.register_handlers(&[contexts, caller]).unwrap();
    Arc::new(registry.into_registries().0)
}

fn emit(
    context: &mut MetaContext,
    registry: &MetaRegistry,
    member: &str,
    value: ConstValue,
) -> Result<TokenStream, String> {
    let client = registry
        .resolve_meta_call(&"ast_emitter_client".into(), &member.into())
        .unwrap();
    let result = context
        .execute_user_meta_fn(&client, vec![value])
        .map_err(|error| error.to_string())?;
    let ConstValue::Expr(Expr {
        kind: ExprKind::Quote { tokens, .. },
        ..
    }) = result
    else {
        return Err("expected a staged quotation".into());
    };
    let mut stream = TokenStream::new();
    for tree in tokens {
        tree.to_tokens(&mut stream);
    }
    Ok(stream)
}

fn lexical(source: &str, file: FileId) -> List<Token> {
    Lexer::new(source, file)
        .filter_map(|token| match token.unwrap() {
            Token {
                kind: TokenKind::Eof,
                ..
            } => None,
            token => Some(token),
        })
        .collect()
}

#[test]
fn checked_public_ast_conversions_preserve_tokens_and_absolute_spans() {
    let registry = syntax_modules();
    let mut context = MetaContext::new().with_registry(registry.clone());
    let parser = FastParser::new();
    let file = FileId::new(47);
    for (member, source) in [
        ("expression", "   price + scale(0x1f, 4)"),
        ("type_syntax", "   &mut List<Int>"),
        ("item_syntax", "   fn read(n: Int) -> Int { n + 4 }"),
        ("pattern_syntax", "   (x, 7)"),
    ] {
        context.source_map.insert(file.raw(), Text::from(source));
        let expected = lexical(source, file);
        let value = match member {
            "expression" => ConstValue::Expr(parser.parse_expr_tokens(&expected).unwrap()),
            "type_syntax" => ConstValue::Type(parser.parse_type_tokens(&expected).unwrap()),
            "item_syntax" => ConstValue::Item(parser.parse_item_tokens(&expected).unwrap()),
            _ => ConstValue::Pattern(
                RecursiveParser::new(expected.as_slice(), file)
                    .parse_pattern()
                    .unwrap(),
            ),
        };
        let result = emit(&mut context, &registry, member, value).unwrap();
        assert_eq!(result.tokens(), &expected, "{member}: {source}");
    }
}

#[test]
fn transformed_nodes_use_their_current_structure_and_unit_cannot_forge_a_syntax_node() {
    let registry = syntax_modules();
    let mut context = MetaContext::new().with_registry(registry.clone());
    let file = FileId::new(9);
    let source = "old + value";
    context.source_map.insert(file.raw(), source.into());
    let span = Span::new(0, source.len() as u32, file);
    let altered = ConstValue::Expr(Expr::literal(Literal::int(73, span)));
    let result = emit(&mut context, &registry, "expression", altered).unwrap();
    assert_eq!(result.tokens().len(), 1);
    assert_eq!(
        result.tokens()[0],
        Token::new(lexical("73", file)[0].kind.clone(), span)
    );
    assert!(emit(&mut context, &registry, "expression", ConstValue::Unit).is_err());
}
