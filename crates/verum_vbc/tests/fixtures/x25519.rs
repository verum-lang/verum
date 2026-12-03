use verum_common::Text;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, VbcCodegen},
};

pub fn program() -> VbcModule {
    // Both scalar/u-coordinate vectors from RFC 7748 section 5.2.
    let vectors = [
        (
            "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4",
            "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
            "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552",
        ),
        (
            "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d",
            "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493",
            "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957",
        ),
    ];
    let mut source = Text::from(
        "module key_agreement;
         fn compare_bytes(actual: &[Byte], expected: &[Byte]) -> Int {
             if actual.len() != expected.len() { return 1; }
             let mut i = 0;
             while i < expected.len() {
                 if actual[i] != expected[i] { return i + 1; }
                 i = i + 1;
             }
             0
         }
         fn main() -> Int {\n",
    );
    for (number, (scalar, point, expected)) in vectors.iter().enumerate() {
        for (binding, hex) in [("s", scalar), ("u", point), ("expected", expected)] {
            let bytes = (0..32)
                .map(|i| format!("0x{}_u8", &hex[2 * i..2 * i + 2]))
                .collect::<verum_common::List<_>>()
                .join(", ");
            source.push_str(&format!("let {binding}{number}: [Byte; 32] = [{bytes}];\n"));
        }
        source.push_str(&format!(
            "let result{number}: [Byte; 32] = scalar_mult(&s{number}[..], &u{number}[..]);
             let mismatch{number} = compare_bytes(&result{number}[..], &expected{number}[..]);
             if mismatch{number} != 0 {{ return mismatch{number}; }}\n"
        ));
    }
    source.push_str("73\n}");
    let mut ast = Parser::new(&source).parse_module().unwrap();
    let mut helpers = Parser::new(include_str!("../../../../core/security/ecc/x25519.vr"))
        .parse_module()
        .unwrap()
        .items;
    helpers.retain(|item| {
        matches!(&item.kind, verum_ast::ItemKind::Function(f)
        if matches!(f.name.as_str(), "input_word" | "scalar_mult" | "multiply_words"))
    });
    assert_eq!(helpers.len(), 3);
    helpers.extend(ast.items);
    ast.items = helpers;
    VbcCodegen::with_config(CodegenConfig::new("key_agreement"))
        .compile_module(&ast)
        .unwrap()
}

pub fn wire(module: &VbcModule) -> VbcModule {
    let bytes = verum_vbc::serialize::serialize_module(module).unwrap();
    verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()
}
