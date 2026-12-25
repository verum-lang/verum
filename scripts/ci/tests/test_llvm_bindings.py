"""Negative controls for the LLVM-C audit, runnable without an installed SDK."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_llvm_bindings as audit


class BindingAudit(unittest.TestCase):
    def test_rust_spelling_and_pointer_levels(self):
        rust = audit.Api()
        audit.read_rust(rust, '''
        unsafe extern "C" {
            pub fn LLVMExample(
                P: *const *const ::libc::c_char, Count: ::libc::size_t,
                Slot: *mut LLVMMetadataRef,
            ) -> *mut ::libc::c_char;
        }
        ''')
        self.assertEqual(rust.functions["LLVMExample"],
                         ("char *", "const char * const *", "size_t", "LLVMMetadataRef *"))
        self.assertNotEqual(audit.rust_type("*mut *const LLVMValueRef"),
                            audit.rust_type("*const *mut LLVMValueRef"))
        with self.assertRaisesRegex(ValueError, "unknown Rust type"):
            audit.rust_type("char")

    def test_unparsed_signature_and_duplicate(self):
        for declaration in ('unsafe extern "Rust" { pub fn LLVMExample(); }',
                            'unsafe extern "C" { pub fn LLVMExample(...); }',
                            'unsafe extern "C" { pub fn LLVMExample(); pub fn LLVMExample(); }'):
            with self.subTest(declaration=declaration), self.assertRaises(ValueError):
                audit.read_rust(audit.Api(), declaration)

    def test_arity_width_return_constness_and_typedef_name(self):
        c = audit.Api(functions={"LLVMExample": ("char *", "size_t", "LLVMValueRef")})
        for wrong in (("char *", "size_t"), ("char *", "unsigned int", "LLVMValueRef"),
                      ("const char *", "size_t", "LLVMValueRef"), ("char *", "size_t", "LLVMTypeRef")):
            rust = audit.Api(functions={"LLVMExample": wrong})
            with self.subTest(wrong=wrong), self.assertRaisesRegex(ValueError, r"LLVMExample: C .*Rust"):
                audit.compare(c, rust, [])

    def test_clang_owning_typedef_and_unrelated_alias(self):
        tag = {"kind": "EnumDecl", "name": "", "id": "e"}
        node = dict(tag, inner=[{"kind": "EnumConstantDecl", "name": "LLVMRet"}])
        alias = {"kind": "TypedefDecl", "name": "LLVMAlias",
                 "inner": [{"kind": "EnumType", "decl": tag}]}
        for owned in ({"kind": "EnumType", "decl": tag, "isTagOwned": True},
                      {"kind": "ElaboratedType", "ownedTagDecl": tag}):
            with self.subTest(owned=owned):
                owner = {"kind": "TypedefDecl", "name": "LLVMOpcode", "inner": [owned]}
                api = audit.c_api({"inner": [node, owner, alias]})
                self.assertEqual(api.values["LLVMRet"], ("LLVMOpcode", 0))
        with self.assertRaisesRegex(ValueError, "unknown C enum"):
            audit.c_api({"inner": [node, alias]})

    def test_clang_enum_evaluated_and_implicit_values(self):
        node = {"kind": "EnumDecl", "name": "LLVMOpcode", "id": "e", "inner": [
            {"kind": "EnumConstantDecl", "name": "LLVMRet", "inner": [
                {"kind": "ImplicitCastExpr", "inner": [{"kind": "ConstantExpr", "value": "1"}]}]},
            {"kind": "EnumConstantDecl", "name": "LLVMBr"},
        ]}
        self.assertEqual(audit.c_api({"inner": [node]}).values["LLVMBr"], ("LLVMOpcode", 2))
        node["inner"][0]["inner"] = [{"kind": "IntegerLiteral", "value": "1"}]
        with self.assertRaisesRegex(ValueError, "LLVMRet: Clang did not fold"):
            audit.c_api({"inner": [node]})

    def test_enum_owner_discriminant_and_flags(self):
        rust = audit.Api()
        audit.read_rust(rust, '''
        #[repr(C)]
        pub enum LLVMOpcode { LLVMRet = 1, LLVMBr }
        pub const LLVMDIFlagPrivate: LLVMDIFlags = 1;
        pub const LLVMDIFlagPublic: LLVMDIFlags = LLVMDIFlagPrivate | (1 << 1);
        ''')
        self.assertEqual(rust.values["LLVMBr"], ("LLVMOpcode", 2))
        self.assertEqual(rust.values["LLVMDIFlagPublic"], ("LLVMDIFlags", 3))
        for owner, value in (("LLVMOpcode", 3), ("LLVMCallConv", 2)):
            with self.subTest(owner=owner), self.assertRaisesRegex(ValueError, "LLVMBr: C .*Rust"):
                audit.compare(audit.Api(values={"LLVMBr": (owner, value)}), rust, [])

    def test_missing_repr_and_unknown_flag_expression(self):
        with self.assertRaisesRegex(ValueError, "missing repr"):
            audit.read_rust(audit.Api(), "pub enum LLVMOpcode { LLVMRet }")
        with self.assertRaisesRegex(ValueError, "unsupported flag expression"):
            audit.flag_value("LLVMDIFlagPublic", "1 & 3", {})

    def test_deprecated_alias_cannot_hide_a_different_value(self):
        c = audit.Api(values={"LLVMDIFlagFixedEnum": ("LLVMDIFlags", 1),
                              "LLVMDIFlagEnumClass": ("LLVMDIFlags", 2)})
        with self.assertRaisesRegex(ValueError, "LLVMDIFlagFixedEnum: expected alias"):
            audit.compare(c, audit.Api(), [])

    def test_missing_architecture_or_single_optional_initializer(self):
        with self.assertRaisesRegex(ValueError, "LLVMInitializeX86Target: missing required"):
            audit.compare(audit.Api(), audit.Api(), ["X86"])
        c = audit.Api(functions={"LLVMInitializeMipsTarget": ("void",)})
        rust = audit.Api(functions={"LLVMInitializeMipsTargetInfo": ("void",)})
        with self.assertRaisesRegex(ValueError, "LLVMInitializeMipsTargetInfo: absent in SDK"):
            audit.compare(c, rust, [])

    def test_missing_core_symbol_and_too_little_overlap(self):
        with self.assertRaisesRegex(ValueError, "LLVMGetVersion: missing Rust"):
            audit.compare(audit.Api(functions={"LLVMGetVersion": ("void",)}), audit.Api(), [])
        with self.assertRaisesRegex(ValueError, "common declarations: coverage 0 below"):
            audit.compare(audit.Api(), audit.Api(), [])


if __name__ == "__main__":
    unittest.main()
