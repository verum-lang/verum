"""Compare Verum's direct LLVM-C declarations and enum values with its installed SDK.

Python 3.11+, clang -fsyntax-only. No link or execution of SDK binaries.
Compare nominal typedefs, pointer qualifiers and enum owners. This is not
layout validation of records, callback typedefs or the separate LTO API.
"""
import argparse
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib


ROOT = Path(__file__).resolve().parents[2]
BINDINGS = Path("crates/llvm/verum_llvm_sys/src/llvm")
# Floors for the pinned SDK. Equality of the two name sets is checked separately.
MIN_CORE = 1195
MIN_RUST_DECLS = 1290
MIN_VALUES = 501
TARGET_PARTS = ("TargetInfo", "Target", "TargetMC", "AsmPrinter", "AsmParser", "Disassembler")
TARGET = re.compile(r"LLVMInitialize(\w+?)(" + "|".join(TARGET_PARTS) + ")")
# Public Rust wrappers for static inline functions from Target.h. These are
# cross-checked independently and never counted as exported SDK declarations.
INLINE = {f"LLVM_Initialize{suffix}": f"LLVMInitialize{suffix}" for suffix in (
    "AllTargetInfos", "AllTargets", "AllTargetMCs", "AllAsmPrinters", "AllAsmParsers",
    "AllDisassemblers", "NativeTarget", "NativeAsmParser", "NativeAsmPrinter", "NativeDisassembler",
)}
VARIANTS = {
    "LLVMPoisonValueKind": "LLVMPoisonValueValueKind",
    "LLVMNoDuplicatesComdatSelectionKind": "LLVMNoDeduplicateComdatSelectionKind",
    **{f"LLVMDWARFEmissionKind{k}": f"LLVMDWARFEmission{k}" for k in ("Full", "None", "LineTablesOnly")},
}
# Four anonymous C enums are represented by the following named Rust groups.
ANONYMOUS = {
    "LLVMAttributeReturnIndex": "LLVMAttributeIndex",
    "LLVMFastMathAllowReassoc": "LLVMFastMathFlags",
    "LLVMGEPFlagInBounds": "LLVMGEPNoWrapFlags",
    "LLVMMDStringMetadataKind": "LLVMMetadataKind",
}
TYPES = {
    "c_char": "char", "c_void": "void", "c_uint": "unsigned int", "c_int": "int",
    "c_ulonglong": "unsigned long long", "c_longlong": "long long", "c_double": "double",
    "size_t": "size_t", "usize": "size_t", "u8": "uint8_t", "u16": "uint16_t", "u32": "uint32_t",
    "u64": "uint64_t", "i64": "int64_t",
}


@dataclass
class Api:
    functions: dict[str, tuple[str, ...]] = field(default_factory=dict)
    values: dict[str, tuple[str, int]] = field(default_factory=dict)


def insert(table, key, value):
    if key in table:
        raise ValueError(f"duplicate declaration of {key}")
    table[key] = value


def c_type(spelling):
    spelling = re.sub(r"^(enum|struct)\s+", "", spelling.strip())
    return " ".join(spelling.replace("*", " * ").split())


def rust_type(spelling):
    """Print Rust's outermost-first pointer chain as a C declaration."""
    spelling = re.sub(r"(?:::)?(?:libc|std::ffi|self)::", "", spelling.strip())
    match = re.fullmatch(r"((?:\*(?:mut|const)\s+)*)\s*(\w+)", spelling)
    if not match:
        raise ValueError(f"unsupported Rust type {spelling!r}")
    if match[2] not in TYPES and not match[2].startswith("LLVM"):
        raise ValueError(f"unknown Rust type {match[2]}")
    base = TYPES.get(match[2], match[2])
    for qual in reversed(re.findall(r"\*(\w+)", match[1])):
        if qual == "const":
            base = base + " const" if base.endswith("*") else "const " + base
        base += " *"
    return base


def c_api(ast):
    api = Api()
    nodes = ast["inner"]
    owners = {}
    for node in nodes:
        if node["kind"] != "TypedefDecl":
            continue
        # Host Clang can express the owning typedef via an ElaboratedType
        # or directly on EnumType. A mere alias also has decl, but never
        # owns the tag and must not rename its discriminants.
        for sub in node.get("inner", []):
            tag = sub.get("ownedTagDecl")
            if sub["kind"] == "EnumType" and sub.get("isTagOwned"):
                tag = sub["decl"]
            if tag and tag["kind"] == "EnumDecl":
                insert(owners, tag["id"], node["name"])
    for node in nodes:
        name = node.get("name", "")
        if node["kind"] == "FunctionDecl" and name.startswith("LLVM"):
            if name in INLINE.values() and not node.get("inline"):
                raise ValueError(f"{name}: expected a static inline initializer")
            if node.get("variadic"):
                raise ValueError(f"{name}: unexpected variadic function")
            result = node["type"]["qualType"].split("(", 1)[0]
            args = [c_type(p["type"]["qualType"]) for p in node.get("inner", [])
                    if p["kind"] == "ParmVarDecl"]
            insert(api.functions, name, (c_type(result), *args))
        if node["kind"] != "EnumDecl":
            continue
        cases = [c for c in node.get("inner", []) if c["kind"] == "EnumConstantDecl"]
        if not cases or not cases[0]["name"].startswith(("LLVM", "CSK_")):
            continue
        owner = owners.get(node["id"]) or name or ANONYMOUS.get(cases[0]["name"])
        if not owner:
            raise ValueError(f"unknown C enum beginning with {cases[0]['name']}")
        value = 0
        for case in cases:
            # Clang folds explicit values into ConstantExpr, sometimes below
            # an ImplicitCastExpr. Never infer a missing evaluated expression.
            children = [c for c in case.get("inner", []) if not c["kind"].endswith("Attr")]
            if children:
                expr, = children
                if expr["kind"] == "ImplicitCastExpr":
                    expr, = expr["inner"]
                if expr["kind"] != "ConstantExpr" or "value" not in expr:
                    raise ValueError(f"{case['name']}: Clang did not fold enum value")
                value = int(expr["value"])
            insert(api.values, case["name"], (owner, value))
            value += 1
    return api


def flag_value(name, expr, values):
    # LLVMAttributeFunctionIndex is -1 in Core.h, stored in unsigned LLVMAttributeIndex.
    if name == "LLVMAttributeFunctionIndex" and expr.strip() == "!0":
        return -1
    result = 0
    for part in expr.split("|"):
        part = part.strip()
        if part.startswith("(") and part.endswith(")"):
            part = part[1:-1].strip()
        if part in values:
            result |= values[part][1]
        elif shift := re.fullmatch(r"(\d+)(?:\s*<<\s*(\d+))?", part):
            result |= int(shift[1]) << int(shift[2] or 0)
        else:
            raise ValueError(f"{name}: unsupported flag expression {part!r}")
    return result


def read_rust(api, text):
    # These generated-style modules use simple named types and flat C enums.
    # Reject unsupported constructs instead of counting partial declarations.
    if re.search(r"/\*|#\s*\[\s*(?:cfg|link_name|path)\b", text):
        raise ValueError("conditional, redirected or block-commented declarations need review")
    text = re.sub(r"#\[(?!repr\b)[^\]]*\]", "", text)
    count = 0
    for block in re.findall(r'unsafe\s+extern\s+"C"\s*\{([^{}]*)\}', text):
        for name, args, ret in re.findall(r"pub fn (LLVM\w+)\s*\(([^()]*)\)\s*(?:->\s*([^;]+))?;", block):
            params = []
            for arg in args.rstrip().removesuffix(",").split(","):
                if not arg.strip():
                    continue
                parameter = re.fullmatch(r"\s*\w+\s*:\s*(.+)", arg, re.S)
                if not parameter:
                    raise ValueError(f"{name}: unsupported parameter {arg!r}")
                params.append(rust_type(parameter[1]))
            insert(api.functions, name, (rust_type(ret) if ret else "void", *params))
            count += 1
    if count != len(re.findall(r"\bfn\s+LLVM\w+\b", text)):
        raise ValueError("unparsed LLVM function or wrong extern ABI")
    for representation, owner, body in re.findall(
            r"(#\[repr\(C\)\]\s*)?pub enum (LLVM\w+)\s*\{([^{}]*)\}", text):
        if not body.strip():
            continue  # opaque handle
        if not representation:
            raise ValueError(f"{owner}: missing repr(C)")
        value = 0
        for item in body.strip().removesuffix(",").split(","):
            case = re.fullmatch(r"(\w+)(?:\s*=\s*(0x[0-9a-fA-F]+|\d+))?", item.strip())
            if not case:
                raise ValueError(f"{owner}: unsupported enum item {item!r}")
            if case[2]:
                value = int(case[2], 0)
            insert(api.values, VARIANTS.get(case[1], case[1]), (owner, value))
            value += 1
    for name, ty, expr in re.findall(
            r"pub const (LLVM(?:DIFlag|GEPFlag|FastMath|Attribute)\w+):\s*([:\w]+)\s*=\s*([^;]+);", text):
        owner = ty
        if name.startswith(("LLVMAttribute", "LLVMFastMath")):
            if rust_type(ty) != "unsigned int":
                raise ValueError(f"{name}: expected unsigned int, got {ty}")
            owner = "LLVMAttributeIndex" if name.startswith("LLVMAttribute") else "LLVMFastMathFlags"
        insert(api.values, name, (owner, flag_value(name, expr, api.values)))


def rust_api(root):
    api = Api()
    source = root / BINDINGS
    if not re.search(r"^pub mod llvm;", (source.parent / "lib.rs").read_text(encoding="utf-8"), re.M):
        raise ValueError("LLVM bindings disconnected from verum_llvm_sys")
    pending = [source / "mod.rs"]
    while pending:
        path = pending.pop()
        text = path.read_text(encoding="utf-8")
        text = re.sub(r"//[^\n]*", "", text)
        try:
            read_rust(api, text)
        except ValueError as error:
            raise ValueError(f"{path}: {error}") from error
        # Follow declared modules, including the inline transforms namespace.
        directory = path.parent if path.name == "mod.rs" else path.with_suffix("")
        children = [(directory, child) for child in re.findall(r"^pub mod (\w+);", text, re.M)]
        for namespace, body in re.findall(r"^pub mod (\w+) \{([^{}]*)\}", text, re.M):
            children.extend((directory / namespace, child) for child in re.findall(r"pub mod (\w+);", body))
        for folder, name in children:
            files = [p for p in (folder / f"{name}.rs", folder / name / "mod.rs") if p.is_file()]
            if len(files) != 1:
                raise ValueError(f"{path}: missing or ambiguous module {name}")
            pending.extend(files)
    return api


def compare(c, rust, required_targets):
    problems = []
    direct = rust.functions.keys() - INLINE.keys()
    sdk = c.functions.keys() - set(INLINE.values())
    shared = direct & sdk
    core = {n for n in shared if not TARGET.fullmatch(n)}
    # Targets.def varies by build. Require all six initializers of every
    # supported backend. Never waive an absent symbol for a present backend.
    present = {m[1] for n in sdk if (m := TARGET.fullmatch(n))}
    required = {f"LLVMInitialize{arch}{part}" for arch in required_targets for part in TARGET_PARTS}
    if not required:
        problems.append("missing configured target architectures")
    # A single misspelling must not create an unchecked target family.
    for side, names in (("SDK", sdk), ("Rust", direct)):
        targets = {m[1] for n in names if (m := TARGET.fullmatch(n))}
        for arch in sorted(targets):
            for part in ("TargetInfo", "Target", "TargetMC"):
                name = f"LLVMInitialize{arch}{part}"
                if name not in names:
                    problems.append(f"{name}: incomplete {side} target group")
    for name in sorted((required - sdk) | (required - direct)):
        problems.append(f"{name}: missing required target initializer")
    excluded = set()
    for name in sorted(direct - sdk):
        target = TARGET.fullmatch(name)
        if target and target[1] not in present and target[1] not in required_targets:
            excluded.add(name)
        else:
            problems.append(f"{name}: absent in SDK")
    for name in sorted(sdk - direct):
        if not TARGET.fullmatch(name):
            problems.append(f"{name}: missing Rust declaration")
    for name in sorted(shared | INLINE.keys()):
        expected = c.functions.get(INLINE.get(name, name))
        actual = rust.functions.get(name)
        if expected is None or actual is None:
            problems.append(f"{name}: missing inline initializer in C or Rust")
        elif len(expected) != len(actual):
            problems.append(f"{name}: C arity {len(expected) - 1}, Rust {len(actual) - 1}")
        else:
            for index, (left, right) in enumerate(zip(expected, actual)):
                if left != right:
                    slot = f"argument {index}" if index else "return"
                    problems.append(f"{name}: C {slot} {left}, Rust {right}")

    # DebugInfo.h marks this duplicate spelling as deprecated. Check that
    # it really aliases the live spelling before excluding it from coverage.
    alias = "LLVMDIFlagFixedEnum"
    if alias not in c.values or c.values[alias] != c.values.get("LLVMDIFlagEnumClass"):
        problems.append(f"{alias}: expected alias of LLVMDIFlagEnumClass")
    for name in sorted((c.values.keys() - {alias}) | rust.values.keys()):
        expected = c.values.get(name)
        actual = rust.values.get(name)
        if expected != actual:
            problems.append(f"{name}: C (owner, value) {expected}, Rust {actual}")
    values = len((c.values.keys() & rust.values.keys()) - {alias})
    for name, count, minimum in (("common declarations", len(core), MIN_CORE),
                                 ("Rust declarations", len(direct), MIN_RUST_DECLS),
                                 ("enum and flag values", values, MIN_VALUES)):
        if count < minimum:
            problems.append(f"{name}: coverage {count} below {minimum}")
    if problems:
        raise ValueError("\n".join(problems))
    return (f"{len(shared)} direct LLVM-C signatures ({len(core)} common), "
            f"{len(INLINE)} inline initializer signatures, {values} enum and flag values. "
            f"Out of scope: {len(excluded)} Rust initializers for absent targets, "
            f"{len(sdk - direct)} extra SDK initializers, one deprecated C alias.")


def sdk_ast(prefix, clang, version):
    include = prefix / "include"
    config = (include / "llvm/Config/llvm-config.h").read_text(encoding="utf-8")
    actual = re.findall(r'^#define\s+LLVM_VERSION_STRING\s+"([^"]+)"', config, re.M)
    if actual != [version]:
        raise ValueError(f"{prefix}: LLVM_VERSION_STRING {actual}, expected {version}")
    # The blake3 and LTO headers have their own lower-case APIs.
    headers = sorted(p.relative_to(include).as_posix() for p in (include / "llvm-c").rglob("*.h")
                     if p.name not in {"blake3.h", "lto.h"})
    if len(headers) < 28 or "llvm-c/Core.h" not in headers or "llvm-c/Target.h" not in headers:
        raise ValueError(f"{prefix}: incomplete LLVM-C headers")
    source = "".join(f"#include <{name}>\n" for name in headers)
    command = [clang, "-x", "c", "-fsyntax-only", "-Xclang", "-ast-dump=json",
               "-isystem", str(include), "-"]
    result = subprocess.run(command, input=source.encode(), stdout=subprocess.PIPE, check=True, timeout=90)
    return json.loads(result.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, required=True, help="installed LLVM SDK")
    parser.add_argument("--clang", default="clang", help="Clang C frontend executable")
    args = parser.parse_args()
    try:
        config = tomllib.loads((ROOT / "llvm/llvm.toml").read_text(encoding="utf-8"))["llvm"]
        version = config["tag"].removeprefix("llvmorg-")
        ast = sdk_ast(args.prefix.resolve(strict=True), args.clang, version)
        print(f"LLVM {version}: {compare(c_api(ast), rust_api(ROOT), config['targets'])}")
    except (KeyError, OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"LLVM-C binding audit failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
