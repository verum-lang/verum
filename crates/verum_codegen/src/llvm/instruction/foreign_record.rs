//! Marshal one borrowed, flat C record between native Verum word slots and
//! its declared C ABI. Opaque/nested layouts still require their own lowering.
use crate::llvm::{
    context::FunctionContext,
    error::{BuildExt, LlvmLoweringError, Result},
    vbc_lowering::instruction_flow::foreign::Storage,
};
use verum_common::Maybe;
use verum_llvm::values::{BasicValue, InstructionOpcode, PointerValue};
use verum_vbc::{
    VbcModule,
    module::{CType, FfiStructLayout},
    types::{TypeId, TypeKind, TypeRef},
};

fn integer_field(kind: CType) -> Maybe<(u16, bool)> {
    Some(match kind {
        CType::Bool | CType::U8 => (1, false),
        CType::I8 => (1, true),
        CType::U16 => (2, false),
        CType::I16 => (2, true),
        CType::U32 => (4, false),
        CType::I32 => (4, true),
        CType::U64 | CType::Size => (8, false),
        CType::I64 | CType::Ssize => (8, true),
        _ => return None,
    })
}

pub(super) fn supports_layout(layout: &FfiStructLayout) -> bool {
    if !(1..=16).contains(&layout.align)
        || !layout.align.is_power_of_two()
        || layout.size == 0
        || layout.size > 4096
        || layout.size % u32::from(layout.align) != 0
        || layout.fields.is_empty()
        || layout.fields.len() > 128
    {
        return false;
    }
    let mut previous_end = 0_u32;
    layout.fields.iter().all(|field| {
        let Some((size, _)) = integer_field(field.c_type) else {
            return false;
        };
        let Some(end) = field.offset.checked_add(u32::from(size)) else {
            return false;
        };
        let valid = field.nested_layout.is_none()
            && field.size == size
            && field.align == size
            && field.align <= layout.align
            && previous_end.next_multiple_of(u32::from(size)) == field.offset
            && end <= layout.size;
        previous_end = end;
        valid
    }) && previous_end.next_multiple_of(u32::from(layout.align)) == layout.size
}

fn field_owner(kind: CType) -> Maybe<TypeId> {
    Some(match kind {
        CType::Bool => TypeId::BOOL,
        CType::U8 => TypeId::U8,
        CType::I8 => TypeId::I8,
        CType::U16 => TypeId::U16,
        CType::I16 => TypeId::I16,
        CType::U32 => TypeId::U32,
        CType::I32 => TypeId::I32,
        CType::U64 | CType::Size => TypeId::U64,
        CType::I64 | CType::Ssize => TypeId::I64,
        _ => return None,
    })
}

#[derive(Clone, Copy)]
pub(super) struct Argument<'ctx> {
    owner: PointerValue<'ctx>,
    pub address: PointerValue<'ctx>,
    pub layout_index: u16,
}

pub(super) fn prepare<'ctx>(
    ctx: &mut FunctionContext<'_, 'ctx>,
    module: &VbcModule,
    layout_index: u16,
    layout: &FfiStructLayout,
    source: Storage,
    owner: PointerValue<'ctx>,
    previous: &[Argument<'ctx>],
) -> Result<Argument<'ctx>> {
    let Storage::Record {
        owner: id, fields, ..
    } = source
    else {
        return Err(LlvmLoweringError::internal(
            "expected a selected foreign record allocation",
        ));
    };
    let declaration = module
        .get_type(id)
        .ok_or_else(|| LlvmLoweringError::unsupported("foreign record has no declared owner"))?;
    let c_record = declaration.source_declaration.as_ref().is_some_and(|source| {
        source.generics.is_empty() && source.attributes.iter().any(|attr| attr.name.as_str() == "repr"
            && attr.args.iter().flatten().any(|arg| matches!(&arg.kind,
                verum_ast::ExprKind::Path(path) if path.as_ident().is_some_and(|name|name.as_str().eq_ignore_ascii_case("C")))))
    });
    let name = module.get_string(layout.name).unwrap_or("<unknown>");
    if !c_record
        || declaration.kind != TypeKind::Record
        || declaration.is_transparent_wrapper
        || !declaration.declared_layout.is_some_and(|d| {
            d.size == u64::from(layout.size) && d.alignment == u64::from(layout.align)
        })
        || layout.verum_type.is_some_and(|expected| id != expected)
        || module.get_string(declaration.name) != module.get_string(layout.name)
        || declaration.fields.len() != fields as usize
        || layout.fields.len() != fields as usize
    {
        return Err(LlvmLoweringError::unsupported(format!(
            "native FFI aggregate requires field adaptation: {name} has no matching concrete C record declaration for type {}",
            id.0
        )));
    }
    for (i, (field, physical)) in declaration.fields.iter().zip(&layout.fields).enumerate() {
        let spelling = module.get_string(field.type_name);
        let word_type = match physical.c_type {
            CType::Size => matches!(spelling, Some("USize" | "UIntSize" | "Usize" | "usize")),
            CType::Ssize => matches!(spelling, Some("ISize" | "IntSize" | "Isize" | "isize")),
            _ => true,
        };
        if !word_type
            || field.offset as usize != i * 8
            || module
                .field_id_to_name
                .get(physical.name.0 as usize)
                .map(|name| name.as_str())
                != module.get_string(field.name)
            || !matches!(field.declaration_type.as_ref(), Some(TypeRef::Concrete(ty)) if Some(*ty) == field_owner(physical.c_type))
        {
            return Err(LlvmLoweringError::unsupported(format!(
                "native FFI aggregate requires field adaptation: {name} field {i} does not match its physical name, offset or type"
            )));
        }
    }
    ctx.foreign_record_bytes = ctx
        .foreign_record_bytes
        .checked_add(layout.size)
        .filter(|&bytes| bytes <= 65536)
        .ok_or_else(|| {
            LlvmLoweringError::unsupported("native foreign record temporaries exceed 64 KiB")
        })?;
    let context = ctx.llvm_context();
    let local = context.create_builder();
    let entry = ctx
        .function()
        .get_first_basic_block()
        .ok_or_else(|| LlvmLoweringError::internal("foreign record frame has no entry"))?;
    if let Some(first) = entry
        .get_instructions()
        .find(|i| i.get_opcode() != InstructionOpcode::Phi)
    {
        local.position_before(&first);
    } else {
        local.position_at_end(entry);
    }
    let bytes = context.i8_type().array_type(layout.size);
    let storage = local
        .build_alloca(bytes, "ffi_packed_record")
        .or_llvm_err()?;
    storage
        .as_instruction_value()
        .ok_or_else(|| LlvmLoweringError::internal("foreign temporary has no allocation"))?
        .set_alignment(u32::from(layout.align))
        .map_err(|error| LlvmLoweringError::internal(format!("foreign alignment: {error:?}")))?;
    ctx.builder()
        .build_store(storage, bytes.const_zero())
        .or_llvm_err()?;
    let mut address = storage;
    // Two actual aliases of the same layout must remain aliases during the C call.
    for first in previous
        .iter()
        .filter(|first| first.layout_index == layout_index)
    {
        let same = ctx
            .builder()
            .build_int_compare(
                verum_llvm::IntPredicate::EQ,
                owner,
                first.owner,
                "ffi_record_alias",
            )
            .or_llvm_err()?;
        address = ctx
            .builder()
            .build_select(same, first.address, address, "ffi_record_argument")
            .or_llvm_err()?
            .into_pointer_value();
    }
    let arg = Argument {
        owner,
        address,
        layout_index,
    };
    arg.copy(ctx, layout, false)?;
    Ok(arg)
}

impl<'ctx> Argument<'ctx> {
    pub(super) fn copy(
        self,
        ctx: &FunctionContext<'_, 'ctx>,
        layout: &FfiStructLayout,
        write_back: bool,
    ) -> Result<()> {
        let context = ctx.llvm_context();
        let builder = ctx.builder();
        let word = context.i64_type();
        for (index, field) in layout.fields.iter().enumerate() {
            let (width, signed) = integer_field(field.c_type).ok_or_else(|| {
                LlvmLoweringError::unsupported("unsupported packed foreign field")
            })?;
            let narrow = context.custom_width_int_type(u32::from(width) * 8);
            let offset = verum_common::layout::OBJECT_HEADER_SIZE + 8 * index as u64;
            // SAFETY: the selected producer owns all word slots. supports_layout
            // bounded every physical field inside the separately aligned C buffer.
            let slot = unsafe {
                builder.build_gep(
                    context.i8_type(),
                    self.owner,
                    &[word.const_int(offset, false)],
                    "ffi_verum_slot",
                )
            }
            .or_llvm_err()?;
            // SAFETY: the physical offset and width were validated together.
            let field_ptr = unsafe {
                builder.build_gep(
                    context.i8_type(),
                    self.address,
                    &[word.const_int(u64::from(field.offset), false)],
                    "ffi_c_field",
                )
            }
            .or_llvm_err()?;
            if write_back {
                let value = builder
                    .build_load(narrow, field_ptr, "ffi_returned_field")
                    .or_llvm_err()?
                    .into_int_value();
                value
                    .as_instruction_value()
                    .ok_or_else(|| {
                        LlvmLoweringError::internal("foreign field has no load instruction")
                    })?
                    .set_alignment(1)
                    .map_err(|e| LlvmLoweringError::internal(format!("field alignment: {e:?}")))?;
                let value = if field.c_type == CType::Bool {
                    let flag = builder
                        .build_int_compare(
                            verum_llvm::IntPredicate::NE,
                            value,
                            narrow.const_zero(),
                            "ffi_bool",
                        )
                        .or_llvm_err()?;
                    builder
                        .build_int_z_extend(flag, word, "ffi_bool_word")
                        .or_llvm_err()?
                } else if width == 8 {
                    value
                } else if signed {
                    builder
                        .build_int_s_extend(value, word, "ffi_signed_word")
                        .or_llvm_err()?
                } else {
                    builder
                        .build_int_z_extend(value, word, "ffi_unsigned_word")
                        .or_llvm_err()?
                };
                builder.build_store(slot, value).or_llvm_err()?;
            } else {
                let value = builder
                    .build_load(word, slot, "ffi_value_word")
                    .or_llvm_err()?
                    .into_int_value();
                let value = if width == 8 {
                    value
                } else {
                    builder
                        .build_int_truncate(value, narrow, "ffi_narrow_field")
                        .or_llvm_err()?
                };
                builder
                    .build_store(field_ptr, value)
                    .or_llvm_err()?
                    .set_alignment(1)
                    .map_err(|e| LlvmLoweringError::internal(format!("field alignment: {e:?}")))?;
            }
        }
        Ok(())
    }
}
