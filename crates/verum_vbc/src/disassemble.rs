//! VBC module disassembler.
//!
//! Produces human-readable text representation of VBC bytecode modules.
//! Used by `--emit-vbc` to dump compiled bytecode for debugging.

use std::fmt::Write;

use crate::error::{VbcError, VbcResult};
use crate::instruction::{Instruction, Reg, SysSubOpcode};
use crate::module::{Constant, FunctionDescriptor, VbcModule};
use crate::types::{CbgrTier, Mutability, TypeId, TypeRef};

/// Disassemble a VBC module to human-readable text.
pub fn disassemble_module(module: &VbcModule) -> String {
    let mut out = String::with_capacity(4096);
    write_module(&mut out, module).expect("fmt::Write to String never fails");
    out
}

fn write_module(out: &mut String, module: &VbcModule) -> std::fmt::Result {
    writeln!(out, "; VBC Module: {}", module.name)?;
    writeln!(
        out,
        "; Functions: {}, Constants: {}, Types: {}, Strings: {}",
        module.functions.len(),
        module.constants.len(),
        module.types.len(),
        module.strings.len(),
    )?;
    writeln!(out)?;

    // Constants
    if !module.constants.is_empty() {
        writeln!(out, "; === Constants ===")?;
        for (i, c) in module.constants.iter().enumerate() {
            write!(out, ";   #{}: ", i)?;
            write_constant(out, module, c)?;
            writeln!(out)?;
        }
        writeln!(out)?;
    }

    // Types
    if !module.types.is_empty() {
        writeln!(out, "; === Types ===")?;
        for td in &module.types {
            let tid = td.id.0;
            let name = module.get_string(td.name).unwrap_or("?");
            writeln!(out, ";   T{}: {} ({:?})", tid, name, td.kind)?;
        }
        writeln!(out)?;
    }

    for func in &module.functions {
        match write_function(out, module, func, false) {
            Ok(()) => writeln!(out)?,
            Err(error) => writeln!(
                out,
                "; fn {} [{}]: {error}",
                module.get_string(func.name).unwrap_or("?"),
                func.id.0
            )?,
        }
    }
    Ok(())
}

/// Failure shared by both execution tiers. Function IDs are linked module
/// slots, not source order, native addresses or cross-module relocation IDs.
pub const INVALID_FUNCTION: &str =
    "DEBUG_DISASSEMBLE requires a valid module function ID with a VBC body";

/// Inspect a function without executing it. A missing or declaration-only
/// slot has no listing. A malformed body is a decoding error, never a partial
/// result. Prefer the original bytes on both tiers: the LLVM driver also
/// caches decoded instructions with rewritten branch displacements.
pub fn runtime_listing(
    module: &VbcModule,
    id: crate::module::FunctionId,
) -> crate::error::VbcResult<Option<verum_common::Text>> {
    let Some(func) = module.get_function(id) else {
        return Ok(None);
    };
    if func.id != id || !func.has_definition() || func.requires_intrinsic_implementation() {
        return Ok(None);
    }
    disassemble_function(module, func).map(|listing| Some(listing.into()))
}

/// Decode one descriptor, including bodies loaded from a serialized archive.
/// Stored offsets are relative to the start of the selected function.
pub fn disassemble_function(
    module: &VbcModule,
    func: &FunctionDescriptor,
) -> crate::error::VbcResult<String> {
    let mut out = String::new();
    write_function(&mut out, module, func, true)?;
    Ok(out)
}

fn write_function(
    out: &mut String,
    module: &VbcModule,
    func: &FunctionDescriptor,
    strict: bool,
) -> crate::error::VbcResult<()> {
    let name = module.get_string(func.name).unwrap_or("?");
    write!(out, "; fn {name}(").expect("writing to String");
    for (index, param) in func.params.iter().enumerate() {
        if index != 0 { out.push_str(", "); }
        let name = module.get_string(param.name).unwrap_or("_");
        write!(out, "{name}: {}", format_type_ref(module, &param.type_ref)).expect("writing to String");
    }
    writeln!(out, ") -> {}  [id={}, regs={}, locals={}]",
        format_type_ref(module, &func.return_type), func.id.0, func.register_count, func.locals_count)
        .expect("writing to String");
    let mut line = |position: usize, instruction: &Instruction| -> VbcResult<()> {
        write!(out, "  {position:04}  ").expect("writing to String");
        if let Instruction::SysExtended { sub_op, operands } = instruction
            && *sub_op == SysSubOpcode::DebugDisassemble.to_byte()
        {
            // The outer decoder treats extended operands as an opaque envelope.
            // Only the diagnostic module dump may render a malformed operation.
            match listing_operands(module, func, position, operands) {
                Ok([dst, source]) => write!(out, "DEBUG_DISASSEMBLE {}, {}", r(&dst), r(&source)),
                Err(error) if strict => return Err(error),
                Err(error) => write!(out, "DEBUG_DISASSEMBLE <{error}>"),
            }
            .expect("writing to String");
        } else {
            write_instruction(out, module, instruction).expect("writing to String");
        }
        out.push('\n');
        Ok(())
    };
    if let Some(instructions) = func.instructions.as_ref().filter(|_| !strict || func.bytecode_length == 0) {
        for (index, instruction) in instructions.iter().enumerate() {
            line(index, instruction)?;
        }
    } else {
        let invalid_range = || crate::error::VbcError::SectionOverflow {
            section: "function bytecode",
            offset: func.bytecode_offset,
            size: func.bytecode_length,
        };
        let start = func.bytecode_offset as usize;
        let end = start
            .checked_add(func.bytecode_length as usize)
            .ok_or_else(invalid_range)?;
        let code = module.bytecode.get(start..end).ok_or_else(invalid_range)?;
        let mut pc = 0;
        while pc < code.len() {
            let start = pc;
            let instruction = crate::bytecode::decode_instruction(code, &mut pc)?;
            line(start, &instruction)?;
        }
    }
    Ok(())
}

fn listing_operands(
    module: &VbcModule,
    func: &FunctionDescriptor,
    position: usize,
    operands: &[u8],
) -> VbcResult<[Reg; 2]> {
    if module.header.version_minor < crate::format::DISASSEMBLY_VERSION {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: position,
            reason: "DEBUG_DISASSEMBLE requires VBC 2.153".into(),
        });
    }
    let regs = crate::encoding::decode_disassembly(operands, &mut 0).map_err(|error| {
        VbcError::InvalidInstructionEncoding {
            offset: position,
            reason: format!("DEBUG_DISASSEMBLE operands: {error}"),
        }
    })?;
    for reg in regs {
        if reg.0 >= func.register_count {
            return Err(VbcError::RegisterOutOfBounds {
                reg: reg.0,
                max: func.register_count,
                context: format!("fn#{}@0x{position:x} DEBUG_DISASSEMBLE", func.id.0),
            });
        }
    }
    Ok(regs)
}

fn write_constant(out: &mut String, module: &VbcModule, c: &Constant) -> std::fmt::Result {
    match c {
        Constant::Int(v) => write!(out, "Int({})", v),
        Constant::Int128 { raw, signed } => {
            if *signed {
                write!(out, "Int128({})", *raw as i128)
            } else {
                write!(out, "UInt128({})", raw)
            }
        }
        Constant::Float(v) => write!(out, "Float({:?})", v),
        Constant::String(sid) => {
            let s = module.get_string(*sid).unwrap_or("?");
            if s.len() > 60 && s.chars().nth(60).is_some() {
                // Keep escapes intact and the truncation marker outside the literal.
                let preview = verum_common::text_utf8::truncate_chars(s, 57);
                write!(out, "String({preview:?}...)")
            } else {
                write!(out, "String({:?})", s)
            }
        }
        Constant::Type(tr) => write!(out, "Type({})", format_type_ref(module, tr)),
        Constant::Function(fid) => {
            let name = module
                .get_function(*fid)
                .and_then(|f| module.get_string(f.name))
                .unwrap_or("?");
            write!(out, "Function({}={})", fid.0, name)
        }
        Constant::Protocol(pid) => write!(out, "Protocol({})", pid.0),
        Constant::Array(elems) => write!(out, "Array([{}])", elems.len()),
        Constant::Bytes(b) => write!(out, "Bytes({} bytes)", b.len()),
    }
}

fn format_type_ref(module: &VbcModule, tr: &TypeRef) -> String {
    match tr {
        TypeRef::Concrete(tid) => format_type_id(module, *tid),
        TypeRef::Generic(p) => format!("T{}", p.0),
        TypeRef::Instantiated { base, args } => {
            let base_name = format_type_id(module, *base);
            let args_str: Vec<String> = args.iter().map(|a| format_type_ref(module, a)).collect();
            format!("{}<{}>", base_name, args_str.join(", "))
        }
        TypeRef::Function { is_async,
            params,
            return_type,
            ..
        } => {
            let params_str: Vec<String> =
                params.iter().map(|p| format_type_ref(module, p)).collect();
            format!(
                "{}fn({}) -> {}",
                if *is_async { "async " } else { "" },
                params_str.join(", "),
                format_type_ref(module, return_type)
            )
        }
        TypeRef::Rank2Function { is_async,
            type_param_count,
            params,
            return_type,
            ..
        } => {
            let params_str: Vec<String> =
                params.iter().map(|p| format_type_ref(module, p)).collect();
            format!(
                "{}fn<{}>({}) -> {}",
                if *is_async { "async " } else { "" },
                type_param_count,
                params_str.join(", "),
                format_type_ref(module, return_type)
            )
        }
        TypeRef::Reference {
            inner,
            mutability,
            tier,
        } => {
            let m = match mutability {
                Mutability::Immutable => "&",
                Mutability::Mutable => "&mut ",
            };
            let t = match tier {
                CbgrTier::Tier0 => "",
                CbgrTier::Tier1 => "checked ",
                CbgrTier::Tier2 => "unsafe ",
            };
            format!("{}{}{}", m, t, format_type_ref(module, inner))
        }
        TypeRef::Tuple(elems) => {
            let elems_str: Vec<String> = elems.iter().map(|e| format_type_ref(module, e)).collect();
            format!("({})", elems_str.join(", "))
        }
        TypeRef::Array { element, length } => {
            format!("[{}; {}]", format_type_ref(module, element), length)
        }
        TypeRef::Slice(inner) => {
            format!("[{}]", format_type_ref(module, inner))
        }
        TypeRef::AssociatedProjection { base, qualifier, assoc, args } => {
            let render = |ty: &TypeRef| format_type_ref(module, ty);
            let suffix = |arguments: &[TypeRef]| if arguments.is_empty() { String::new() }
                else { format!("<{}>", arguments.iter().map(render).collect::<Vec<_>>().join(", ")) };
            let base = if let Some(application) = qualifier {
                format!("<{} as {}{}>", render(base), format_type_id(module, TypeId(application.protocol.0)), suffix(&application.args))
            } else { render(base) };
            format!("{base}.{assoc}{}", suffix(args))
        }
        TypeRef::Dynamic(_) => module.display_type_ref(tr),
        // Const-generic VALUE argument — renders as its literal.
        TypeRef::ConstValue(v) => v.to_string(),
            TypeRef::ConstSequence(values) => values.to_string(),
        TypeRef::RecordFieldProjection { owner, ordinal } =>
            format!("<record-field {}#{ordinal}>", format_type_id(module, *owner)),
    }
}

fn format_type_id(module: &VbcModule, tid: TypeId) -> String {
    match tid {
        TypeId::UNIT => "()".to_string(),
        TypeId::BOOL => "Bool".to_string(),
        TypeId::INT => "Int".to_string(),
        TypeId::FLOAT => "Float".to_string(),
        TypeId::TEXT => "Text".to_string(),
        TypeId::NEVER => "Never".to_string(),
        TypeId::U8 => "U8".to_string(),
        TypeId::U16 => "U16".to_string(),
        TypeId::U32 => "U32".to_string(),
        TypeId::U64 => "U64".to_string(),
        TypeId::I8 => "I8".to_string(),
        TypeId::I16 => "I16".to_string(),
        TypeId::I32 => "I32".to_string(),
        TypeId::F32 => "F32".to_string(),
        TypeId::PTR => "Ptr".to_string(),
        TypeId::LIST => "List".to_string(),
        TypeId::MAP => "Map".to_string(),
        TypeId::SET => "Set".to_string(),
        TypeId::MAYBE => "Maybe".to_string(),
        TypeId::RESULT => "Result".to_string(),
        TypeId::RANGE => "Range".to_string(),
        TypeId::ARRAY => "Array".to_string(),
        TypeId::HEAP => "Heap".to_string(),
        TypeId::SHARED => "Shared".to_string(),
        TypeId::TUPLE => "Tuple".to_string(),
        TypeId::DEQUE => "Deque".to_string(),
        TypeId::CHANNEL => "Channel".to_string(),
        TypeId::BYTE_LIST => "ByteList".to_string(),
        TypeId::BYTE_SLICE => "ByteSlice".to_string(),
        _ => {
            // User-defined type — look up name
            module
                .get_type_name(tid)
                .unwrap_or_else(|| format!("T{}", tid.0))
        }
    }
}

fn r(reg: &Reg) -> String {
    format!("r{}", reg.0)
}

fn func_name(module: &VbcModule, func_id: u32) -> String {
    module
        .get_function(crate::module::FunctionId(func_id))
        .and_then(|f| module.get_string(f.name))
        .map(|s| s.to_string())
        .unwrap_or_else(|| format!("func#{}", func_id))
}

fn str_name(module: &VbcModule, str_id: u32) -> String {
    module
        .get_string(crate::types::StringId(str_id))
        .map(|s| {
            if s.len() > 40 {
                let preview = verum_common::text_utf8::truncate_chars(s, 37);
                format!("{:?}...", preview)
            } else {
                format!("{:?}", s)
            }
        })
        .unwrap_or_else(|| format!("str#{}", str_id))
}

fn reg_range(args: &crate::instruction::RegRange) -> String {
    if args.count == 0 {
        "[]".to_string()
    } else if args.count == 1 {
        format!("[r{}]", args.start.0)
    } else {
        format!(
            "[r{}..r{}]",
            args.start.0,
            args.start.0 + args.count as u16 - 1
        )
    }
}

#[allow(clippy::too_many_lines)]
fn write_instruction(
    out: &mut String,
    module: &VbcModule,
    instr: &Instruction,
) -> std::fmt::Result {
    use Instruction::*;
    match instr {
        // ── Data Movement ──
        Mov { dst, src } => write!(out, "MOV       {}, {}", r(dst), r(src)),
        LoadK { dst, const_id } => {
            let cval = module
                .get_constant(crate::module::ConstId(*const_id))
                .map(|c| {
                    let mut s = String::new();
                    write_constant(&mut s, module, c).ok();
                    s
                })
                .unwrap_or_else(|| format!("#{}", const_id));
            write!(out, "LOAD_K    {}, {}", r(dst), cval)
        }
        LoadI { dst, value } => write!(out, "LOAD_I    {}, {}", r(dst), value),
        LoadF { dst, value } => write!(out, "LOAD_F    {}, {:?}", r(dst), value),
        LoadTrue { dst } => write!(out, "LOAD_TRUE {}", r(dst)),
        LoadFalse { dst } => write!(out, "LOAD_FALSE {}", r(dst)),
        LoadUnit { dst } => write!(out, "LOAD_UNIT {}", r(dst)),
        LoadT { dst, type_ref } => write!(
            out,
            "LOAD_T    {}, {}",
            r(dst),
            format_type_ref(module, type_ref)
        ),
        TypeResource { dst, type_ref } => write!(out, "TYPE_RESOURCE {}, {}", r(dst), format_type_ref(module, type_ref)),
        TargetHasAtomic { dst, type_ref } => write!(out, "TARGET_HAS_ATOMIC {}, {}", r(dst), format_type_ref(module, type_ref)),
        TargetHasFeature { dst, feature } => write!(out, "TARGET_HAS_FEATURE {}, {}", r(dst), r(feature)),
        TypeInspect { dst, type_ref, query } => write!(out, "TYPE_INSPECT {}, {:?}, {}", r(dst), query, format_type_ref(module, type_ref)),
        TypeIdentity { dst, type_ref } => write!(out, "TYPE_IDENTITY {}, {}", r(dst), format_type_ref(module, type_ref)),
        LocalStorage { local, type_ref } => write!(out, "LOCAL_STORAGE {}, {}", r(local), format_type_ref(module, type_ref)),
        StaticSlotRef { dst, slot, type_ref, mutable, thread_local } => write!(out, "STATIC_SLOT_REF {}, {}[{}], {}, {}", r(dst), if *thread_local { "thread" } else { "program" }, slot, format_type_ref(module, type_ref), if *mutable { "write" } else { "read" }),
        ProgramStaticGet { dst, slot } => write!(out, "PROGRAM_STATIC_GET {}, {}", r(dst), slot),
        ProgramStaticSet { slot, value } => write!(out, "PROGRAM_STATIC_SET {}, {}", slot, r(value)),
        TypeLayout { dst, type_ref, property } => write!(out, "TYPE_LAYOUT {}, {:?}, {}", r(dst), property, format_type_ref(module, type_ref)),
        LoadSmallI { dst, value } => write!(out, "LOAD_SI   {}, {}", r(dst), value),
        LoadNil { dst } => write!(out, "LOAD_NIL  {}", r(dst)),

        // ── Type Conversions ──
        CvtIF { dst, src } => write!(out, "CVT_IF    {}, {}", r(dst), r(src)),
        CvtFI { mode, dst, src } => write!(out, "CVT_FI    {}, {} ({:?})", r(dst), r(src), mode),
        CvtIC { dst, src } => write!(out, "CVT_IC    {}, {}", r(dst), r(src)),
        CvtCI { dst, src } => write!(out, "CVT_CI    {}, {}", r(dst), r(src)),
        CvtBI { dst, src } => write!(out, "CVT_BI    {}, {}", r(dst), r(src)),
        CvtToI { dst, src } => write!(out, "CVT_TO_I  {}, {}", r(dst), r(src)),
        CvtToF { dst, src } => write!(out, "CVT_TO_F  {}, {}", r(dst), r(src)),

        // ── Arithmetic ──
        BinaryI { op, dst, a, b } => write!(
            out,
            "{:<10}{}, {}, {}",
            format!("{:?}", op),
            r(dst),
            r(a),
            r(b)
        ),
        BinaryF { op, dst, a, b } => write!(
            out,
            "{:<10}{}, {}, {}",
            format!("{:?}F", op),
            r(dst),
            r(a),
            r(b)
        ),
        BinaryG {
            op,
            dst,
            a,
            b,
            protocol_id,
        } => write!(
            out,
            "{:<10}{}, {}, {} (proto={})",
            format!("{:?}G", op),
            r(dst),
            r(a),
            r(b),
            protocol_id
        ),
        UnaryI { op, dst, src } => write!(out, "{:<10}{}, {}", format!("{:?}", op), r(dst), r(src)),
        UnaryF { op, dst, src } => {
            write!(out, "{:<10}{}, {}", format!("{:?}F", op), r(dst), r(src))
        }
        Not { dst, src } => write!(out, "NOT       {}, {}", r(dst), r(src)),
        Bitwise { op, dst, a, b } => write!(
            out,
            "{:<10}{}, {}, {}",
            format!("{:?}", op),
            r(dst),
            r(a),
            r(b)
        ),

        // ── Comparison ──
        CmpI { op, dst, a, b } => {
            write!(out, "CMP_I     {}, {}, {} ({:?})", r(dst), r(a), r(b), op)
        }
        CmpF { op, dst, a, b } => {
            write!(out, "CMP_F     {}, {}, {} ({:?})", r(dst), r(a), r(b), op)
        }
        CmpG {
            eq,
            dst,
            a,
            b,
            protocol_id,
        } => write!(
            out,
            "CMP_G     {}, {}, {} (eq={}, proto={})",
            r(dst),
            r(a),
            r(b),
            eq,
            protocol_id
        ),
        CmpU { sub_op, dst, a, b } => write!(
            out,
            "CMP_U     {}, {}, {} ({:?})",
            r(dst),
            r(a),
            r(b),
            sub_op
        ),

        // ── Control Flow ──
        Nop => write!(out, "NOP"),
        Jmp { offset } => write!(out, "JMP       {:+}", offset),
        JmpIf { cond, offset } => write!(out, "JMP_IF    {}, {:+}", r(cond), offset),
        JmpNot { cond, offset } => write!(out, "JMP_NOT   {}, {:+}", r(cond), offset),
        JmpCmp { op, a, b, offset } => {
            write!(out, "JMP_CMP   {}, {}, {:+} ({:?})", r(a), r(b), offset, op)
        }
        Ret { value } => write!(out, "RET       {}", r(value)),
        RetV => write!(out, "RET_V"),
        Call { dst, func_id, args } => write!(
            out,
            "CALL      {}, {} {}",
            r(dst),
            func_name(module, *func_id),
            reg_range(args)
        ),
        TailCall { func_id, args } => write!(
            out,
            "TAIL_CALL {} {}",
            func_name(module, *func_id),
            reg_range(args)
        ),
        CallM {
            dst,
            receiver,
            method_id,
            args,
        } => write!(
            out,
            // `method_id` is a STRING-table index (codegen interns the
            // method name via `intern_string`), NOT a function id. Print
            // the interned string; using `func_name` here misreads the
            // index as a function id and prints whatever function happens
            // to share that integer (e.g. a random `*.fs_witness_predicate`),
            // which is actively misleading when debugging dispatch.
            "CALL_M    {}, {}.{} (m#{}) {}",
            r(dst),
            r(receiver),
            str_name(module, *method_id),
            method_id,
            reg_range(args)
        ),
        CallClosureTyped { dst, closure, args, type_ref } => write!(out, "CALL_CLS_TYPED {}, {} {} {:?}", r(dst),
            r(closure), reg_range(args), type_ref),
        CallClosure { dst, closure, args } => write!(
            out,
            "CALL_CLS  {}, {} {}",
            r(dst),
            r(closure),
            reg_range(args)
        ),
        CallR { dst, func, argc } => {
            write!(out, "CALL_R    {}, {} (argc={})", r(dst), r(func), argc)
        }
        NewClosure {
            dst,
            func_id,
            captures,
            ..
        } => {
            let caps: Vec<String> = captures.iter().map(r).collect();
            write!(
                out,
                "NEW_CLS   {}, {} [{}]",
                r(dst),
                func_name(module, *func_id),
                caps.join(", ")
            )
        }

        // ── Memory / Collections ──
        New {
            dst,
            type_id,
            field_count,
        } => {
            let tname = format_type_id(module, TypeId(*type_id));
            write!(
                out,
                "NEW       {}, {} (fields={})",
                r(dst),
                tname,
                field_count
            )
        }
        NewG {
            dst,
            type_id,
            type_args,
        } => {
            let tname = format_type_id(module, TypeId(*type_id));
            let targs: Vec<String> = type_args.iter().map(r).collect();
            write!(
                out,
                "NEW_G     {}, {}<{}> ",
                r(dst),
                tname,
                targs.join(", ")
            )
        }
        GetF {
            dst,
            obj,
            field_idx,
        } => write!(out, "GET_F     {}, {}.{}", r(dst), r(obj), field_idx),
        SetF {
            obj,
            field_idx,
            value,
        } => write!(out, "SET_F     {}.{}, {}", r(obj), field_idx, r(value)),
        GetE { dst, arr, idx } => write!(out, "GET_E     {}, {}[{}]", r(dst), r(arr), r(idx)),
        SetE { arr, idx, value } => write!(out, "SET_E     {}[{}], {}", r(arr), r(idx), r(value)),
        Len {
            dst,
            arr,
            type_hint: _,
        } => write!(out, "LEN       {}, {}", r(dst), r(arr)),
        NewList { dst, capacity_hint } => {
            write!(out, "NEW_LIST  {}, cap={}", r(dst), capacity_hint)
        }
        ListPush { list, val } => write!(out, "LIST_PUSH {}, {}", r(list), r(val)),
        ListPop { dst, list } => write!(out, "LIST_POP  {}, {}", r(dst), r(list)),
        NewMap { dst, capacity_hint } => {
            write!(out, "NEW_MAP   {}, cap={}", r(dst), capacity_hint)
        }
        MapGet { dst, map, key } => write!(out, "MAP_GET   {}, {}[{}]", r(dst), r(map), r(key)),
        MapSet { map, key, val } => write!(out, "MAP_SET   {}[{}], {}", r(map), r(key), r(val)),
        MapContains { dst, map, key } => {
            write!(out, "MAP_HAS   {}, {}[{}]", r(dst), r(map), r(key))
        }
        Clone { dst, src } => write!(out, "CLONE     {}, {}", r(dst), r(src)),
        MapInsert { map, key, value } => {
            write!(out, "MAP_INS   {}[{}], {}", r(map), r(key), r(value))
        }
        NewSet { dst, capacity_hint } => {
            write!(out, "NEW_SET   {}, cap={}", r(dst), capacity_hint)
        }
        SetInsert { set, elem } => write!(out, "SET_INS   {}, {}", r(set), r(elem)),
        SetContains { dst, set, elem } => {
            write!(out, "SET_HAS   {}, {}, {}", r(dst), r(set), r(elem))
        }
        SetRemove { set, elem } => write!(out, "SET_REM   {}, {}", r(set), r(elem)),
        NewRange {
            dst,
            start,
            end,
            inclusive,
        } => write!(
            out,
            "NEW_RANGE {}, {}..{}{}",
            r(dst),
            r(start),
            if *inclusive { "=" } else { "" },
            r(end)
        ),

        // ── Iterators ──
        IterNew { dst, iterable } => write!(out, "ITER_NEW  {}, {}", r(dst), r(iterable)),
        IterNext {
            dst,
            has_next,
            iter,
        } => write!(out, "ITER_NEXT {}, {}, {}", r(dst), r(has_next), r(iter)),
        Iter { dst, iterable } => write!(out, "ITER      {}, {}", r(dst), r(iterable)),

        // ── CBGR ──
        Ref { dst, src } => write!(out, "REF       {}, {}", r(dst), r(src)),
        RefMut { dst, src } => write!(out, "REF_MUT   {}, {}", r(dst), r(src)),
        RefLocal { dst, src } => write!(out, "REF_LOCAL {}, {}", r(dst), r(src)),
        RefObj { dst, src } => write!(out, "REF_OBJ   {}, {}", r(dst), r(src)),
        Deref { dst, ref_reg } => write!(out, "DEREF     {}, {}", r(dst), r(ref_reg)),
        DerefMut { ref_reg, value } => write!(out, "DEREF_MUT {}, {}", r(ref_reg), r(value)),
        ChkRef { ref_reg } => write!(out, "CHK_REF   {}", r(ref_reg)),
        RefChecked { dst, src, mutable } => write!(out, "{} {}, {}", if *mutable { "REF_CHK_MUT" } else { "REF_CHK" }, r(dst), r(src)),
        RefUnsafe { dst, src, mutable } => write!(out, "{} {}, {}", if *mutable { "REF_UNSAFE_MUT" } else { "REF_UNSAFE" }, r(dst), r(src)),
        DropRef { src } => write!(out, "DROP_REF  {}", r(src)),
        RetainCopy { dst, src, counter, type_ref } => write!(out, "RETAIN_COPY {}, {}, {}, {}", r(dst), r(src), r(counter), format_type_ref(module, type_ref)),
        Exp10 { dst, src, type_ref } => write!(out, "EXP10 {}, {}, {}", r(dst), r(src), format_type_ref(module, type_ref)),
        BoundedInteger { op, dst, a, b, type_ref } =>
            write!(out, "BOUNDED_INTEGER {:?} {}, {}, {}, {}", op, r(dst), r(a), r(b), format_type_ref(module, type_ref)),
        RemQuo { dst, a, b, type_ref } => write!(out, "REMQUO {}, {}, {}, {}", r(dst), r(a), r(b), format_type_ref(module, type_ref)),
        ScalarBitcast { dst, src, source, target } => write!(out, "SCALAR_BITCAST {}, {}, {}, {}", r(dst), r(src), format_type_ref(module, source), format_type_ref(module, target)),
        InitMemory { dst, type_ref, zeroed } => write!(out, "INIT_MEMORY {}, {}, {}", r(dst), if *zeroed { "zeroed" } else { "uninit" }, format_type_ref(module, type_ref)),
        CloneTyped { dst, src, type_ref } => write!(out, "CLONE_TYPED {}, {}, {}", r(dst), r(src), format_type_ref(module, type_ref)),
        DropTyped { src, type_ref } => write!(out, "DROP_TYPED {}, {}", r(src), format_type_ref(module, type_ref)),

        // ── Pattern Matching + Variants ──
        IsVar { dst, value, tag } => write!(out, "IS_VAR    {}, {}, tag={}", r(dst), r(value), tag),
        AsVar { dst, value, tag } => write!(out, "AS_VAR    {}, {}, tag={}", r(dst), r(value), tag),
        Unpack {
            dst_start,
            tuple,
            count,
        } => write!(
            out,
            "UNPACK    r{}..r{}, {} (count={})",
            dst_start.0,
            dst_start.0 + *count as u16 - 1,
            r(tuple),
            count
        ),
        Pack {
            dst,
            src_start,
            count,
        } => write!(
            out,
            "PACK      {}, r{}..r{} (count={})",
            r(dst),
            src_start.0,
            src_start.0 + *count as u16 - 1,
            count
        ),
        Switch {
            value,
            default_offset,
            cases,
        } => {
            write!(
                out,
                "SWITCH    {}, default={:+}, {} cases",
                r(value),
                default_offset,
                cases.len()
            )?;
            for (cv, off) in cases.iter().take(5) {
                write!(out, " [{}→{:+}]", cv, off)?;
            }
            if cases.len() > 5 {
                write!(out, " ...")?;
            }
            Ok(())
        }
        GetTag { dst, variant } => write!(out, "GET_TAG   {}, {}", r(dst), r(variant)),
        MakeVariant {
            dst,
            tag,
            field_count,
        } => write!(
            out,
            "MK_VAR    {}, tag={}, fields={}",
            r(dst),
            tag,
            field_count
        ),
        SetVariantData {
            variant,
            field,
            value,
        } => write!(out, "SET_VDATA {}.{}, {}", r(variant), field, r(value)),
        GetVariantData {
            dst,
            variant,
            field,
        } => write!(out, "GET_VDATA {}, {}.{}", r(dst), r(variant), field),
        GetVariantDataRef {
            dst,
            variant,
            field,
        } => write!(out, "GET_VDREF {}, {}.{}", r(dst), r(variant), field),

        // ── String ──
        ToString { dst, src } => write!(out, "TO_STR    {}, {}", r(dst), r(src)),
        Concat { dst, a, b } => write!(out, "CONCAT    {}, {}, {}", r(dst), r(a), r(b)),
        CharToStr { dst, src } => write!(out, "CHR2STR   {}, {}", r(dst), r(src)),

        // ── Generator ──
        GenCreate { dst, func_id, args } => write!(
            out,
            "GEN_NEW   {}, {} {}",
            r(dst),
            func_name(module, *func_id),
            reg_range(args)
        ),
        GenNext { dst, generator } => write!(out, "GEN_NEXT  {}, {}", r(dst), r(generator)),
        GenHasNext { dst, generator } => write!(out, "GEN_HAS   {}, {}", r(dst), r(generator)),

        // ── Async ──
        Spawn { dst, func_id, args, lexical_types } => write!(
            out,
            "SPAWN     {}, {}{} {}",
            r(dst),
            func_name(module, *func_id),
            if lexical_types.is_empty() { String::new() } else { format!("<{lexical_types:?}>") },
            reg_range(args)
        ),
        Await { dst, task } => write!(out, "AWAIT     {}, {}", r(dst), r(task)),
        Yield { value } => write!(out, "YIELD     {}", r(value)),
        Select {
            dst,
            futures,
            handlers,
        } => {
            let futs: Vec<String> = futures.iter().map(r).collect();
            write!(
                out,
                "SELECT    {}, [{}], {} handlers",
                r(dst),
                futs.join(", "),
                handlers.len()
            )
        }
        FutureReady { dst, future } => write!(out, "FUT_READY {}, {}", r(dst), r(future)),
        FutureGet { dst, future } => write!(out, "FUT_GET   {}, {}", r(dst), r(future)),
        AsyncNext { dst, iter } => write!(out, "ASYNC_NXT {}, {}", r(dst), r(iter)),

        // ── Nursery ──
        NurseryInit { dst } => write!(out, "NURS_INIT {}", r(dst)),
        NurserySpawn { dst, nursery, task } => {
            write!(out, "NURS_SPAWN {}, {}, {}", r(dst), r(nursery), r(task))
        }
        NurseryAwaitAll { nursery, success } => {
            write!(out, "NURS_WAIT {}, {}", r(nursery), r(success))
        }
        NurseryCancel { nursery } => write!(out, "NURS_CNCL {}", r(nursery)),

        // ── Context ──
        CtxGet { dst, ctx_type } => write!(out, "CTX_GET   {}, ctx={}", r(dst), ctx_type),
        ProvideContextMethods { ctx_type, value, body_offset, receiver, methods } =>
            write!(out, "CTX_PROVIDE_METHODS ctx={ctx_type}, {}, {receiver:?}, {methods:?}, body={body_offset:+}", r(value)),
        CallContextMethod { dst, receiver, ctx_type, member, args } =>
            write!(out, "CALL_CONTEXT_METHOD {}, {}, ctx={ctx_type}, member={member}, {args:?}", r(dst), r(receiver)),
        CtxProvide {
            ctx_type,
            value,
            body_offset,
        } => write!(
            out,
            "CTX_PROV  ctx={}, {}, body={:+}",
            ctx_type,
            r(value),
            body_offset
        ),
        CtxEnd => write!(out, "CTX_END"),
        CtxCheckNegative {
            ctx_type,
            func_name,
        } => write!(out, "CTX_CHK_NEG ctx={}, func={}", ctx_type, func_name),
        PushContext { name, handler } => write!(out, "PUSH_CTX  name={}, {}", name, r(handler)),
        PopContext { name } => write!(out, "POP_CTX   name={}", name),
        Attenuate {
            dst,
            context,
            capabilities,
        } => write!(
            out,
            "ATTENUATE {}, {}, caps=0x{:02x}",
            r(dst),
            r(context),
            capabilities
        ),

        // ── Debug / Verify ──
        Spec { reg, expected_type } => {
            let tname = format_type_id(module, TypeId(*expected_type));
            write!(out, "SPEC      {}, {}", r(reg), tname)
        }
        Guard {
            reg,
            expected_type,
            deopt_offset,
        } => {
            let tname = format_type_id(module, TypeId(*expected_type));
            write!(
                out,
                "GUARD     {}, {}, deopt={:+}",
                r(reg),
                tname,
                deopt_offset
            )
        }
        Assert { cond, message_id } => write!(
            out,
            "ASSERT    {}, {}",
            r(cond),
            str_name(module, *message_id)
        ),
        Panic { message_id } => write!(out, "PANIC     {}", str_name(module, *message_id)),
        PanicAt { message, file, line, column } => write!(out, "PANIC_AT {}, {}, {}, {}", r(message), r(file), r(line), r(column)),
        TakePanic { message, file, line, column } => write!(out, "TAKE_PANIC {}, {}, {}, {}", r(message), r(file), r(line), r(column)),
        PanicValue { message } => write!(out, "PANIC_VALUE {}", r(message)),
        Unreachable => write!(out, "UNREACHABLE"),
        DebugPrint { value } => write!(out, "DBG_PRINT {}", r(value)),
        // ── Exception Handling ──
        Throw { error } => write!(out, "THROW     {}", r(error)),
        TryBegin { handler_offset } => write!(out, "TRY_BEGIN handler={:+}", handler_offset),
        TryEnd => write!(out, "TRY_END"),
        GetException { dst } => write!(out, "GET_EXC   {}", r(dst)),
        DiscardException { dst } => write!(out, "DISCARD_EXC {}", r(dst)),
        RethrowException => write!(out, "RETHROW_EXC"),

        // ── Stack ──
        Push { src } => write!(out, "PUSH      {}", r(src)),
        Pop { dst } => write!(out, "POP       {}", r(dst)),

        // ── Generic Calls ──
        CallG {
            dst,
            func_id,
            type_args,
            args,
        } => {
            // CallG type args are static TypeRefs (not registers).
            let targs: Vec<String> = type_args.iter().map(|t| format!("{:?}", t)).collect();
            write!(
                out,
                "CALL_G    {}, {}<{}> {}",
                r(dst),
                func_name(module, *func_id),
                targs.join(", "),
                reg_range(args)
            )
        }
        CallV {
            dst,
            receiver,
            vtable_slot,
            args,
        } => write!(
            out,
            "CALL_V    {}, {}.vt[{}] {}",
            r(dst),
            r(receiver),
            vtable_slot,
            reg_range(args)
        ),
        CallC {
            dst,
            cache_id,
            args,
        } => write!(
            out,
            "CALL_C    {}, cache={} {}",
            r(dst),
            cache_id,
            reg_range(args)
        ),
        // ── Autodiff ──
        GradBegin {
            scope_id,
            mode,
            wrt,
        } => {
            let wregs: Vec<String> = wrt.iter().map(r).collect();
            write!(
                out,
                "GRAD_BEGIN scope={}, {:?}, wrt=[{}]",
                scope_id,
                mode,
                wregs.join(", ")
            )
        }
        GradEnd {
            scope_id,
            output,
            grad_out,
            grad_regs,
        } => {
            let gregs: Vec<String> = grad_regs.iter().map(r).collect();
            write!(
                out,
                "GRAD_END  scope={}, out={}, grad_out={}, grads=[{}]",
                scope_id,
                r(output),
                r(grad_out),
                gregs.join(", ")
            )
        }
        GradCheckpoint { id, tensors } => {
            let tregs: Vec<String> = tensors.iter().map(r).collect();
            write!(out, "GRAD_CKPT id={}, [{}]", id, tregs.join(", "))
        }
        GradAccumulate { dst, src } => write!(out, "GRAD_ACC  {}, {}", r(dst), r(src)),
        GradStop { dst, src } => write!(out, "GRAD_STOP {}, {}", r(dst), r(src)),

        // ── Meta ──
        MetaQuote {
            dst,
            bytes_const_id,
        } => write!(out, "META_QUOTE {}, const={}", r(dst), bytes_const_id),
        MetaSplice { src } => write!(out, "META_SPLICE {}", r(src)),
        MetaEval { dst, expr } => write!(out, "META_EVAL {}, {}", r(dst), r(expr)),
        MetaReflect { dst, type_id } => {
            let tname = format_type_id(module, TypeId(*type_id));
            write!(out, "META_REFL {}, {}", r(dst), tname)
        }

        // ── Tensor (common) ──
        // Phase 4: legacy TensorNew/Binop/Unop/Matmul/Reduce/Reshape/
        // Transpose/Slice disassemble arms deleted along with their
        // Instruction variants; sub-opcode forms emitted via
        // `TensorExtended` get rendered by the existing extended-op
        // path further down.
        TensorClone { dst, src } => write!(out, "T_CLONE   {}, {}", r(dst), r(src)),

        // ── GPU (common) ──
        GpuSync { stream } => write!(out, "GPU_SYNC  {}", r(stream)),
        GpuMemcpy {
            dst,
            src,
            direction,
        } => write!(out, "GPU_CPY   {}, {}, dir={}", r(dst), r(src), direction),
        GpuAlloc { dst, size, device } => write!(
            out,
            "GPU_ALLOC {}, size={}, dev={}",
            r(dst),
            r(size),
            r(device)
        ),
        GpuDeviceSync => write!(out, "GPU_DEV_SYNC"),

        // ── Fallback for all remaining exotic instructions ──
        // GPU, tensor, system, extended opcodes — use Debug format
        other => {
            let dbg = format!("{:?}", other);
            // Truncate very long debug strings
            if dbg.len() > 120 {
                write!(out, "{:.120}...", dbg)
            } else {
                write!(out, "{}", dbg)
            }
        }
    }
}

#[cfg(test)]
mod archive_tests {
    use super::*;
    use crate::module::FunctionId;

    #[test]
    fn wire_disassembly_uses_the_exact_descriptor_range_and_id() {
        let mut module = VbcModule::new("archive".into());
        let mut function = FunctionDescriptor::default();
        function.id = FunctionId(71);
        function.name = module.strings.intern("probe");
        module.bytecode.push(0xff);
        function.bytecode_offset = 1;
        crate::bytecode::encode_instruction(&Instruction::LoadI { dst: Reg(1), value: 37 }, &mut module.bytecode);
        crate::bytecode::encode_instruction(&Instruction::Ret { value: Reg(1) }, &mut module.bytecode);
        function.bytecode_length = module.bytecode.len() as u32 - 1;
        module.bytecode.push(0xff);
        let text = disassemble_function(&module, &function).unwrap();
        assert!(text.contains("id=71") && text.contains("LOAD_I    r1, 37") && text.contains("RET       r1"), "{text}");
        function.bytecode_length += 1;
        assert!(disassemble_function(&module, &function).is_err());
        function.bytecode_offset = u32::MAX;
        assert!(disassemble_function(&module, &function).is_err());
    }
}
