//! Binary encoding primitives for VBC format.
//!
//! This module provides utilities for encoding and decoding:
//! - Variable-length integers (VarInt)
//! - Signed variable-length integers (SignedVarInt)
//! - Fixed-width integers
//! - Floating point numbers
//! - Registers and register ranges
//!
//! # VarInt Encoding
//!
//! Uses continuation bit encoding:
//! - Each byte has 7 data bits and 1 continuation bit (MSB)
//! - If continuation bit is 1, more bytes follow
//! - Values 0-127 encode in 1 byte
//!
//! ```text
//! 0xxxxxxx - 7 bits (0-127)
//! 1xxxxxxx 0xxxxxxx - 14 bits (128-16383)
//! 1xxxxxxx 1xxxxxxx 0xxxxxxx - 21 bits
//! ... up to 9 bytes for 64-bit values
//! ```

use std::io::{Read, Write};

use crate::error::{VbcError, VbcResult};
use crate::instruction::{Reg, RegRange};

// ============================================================================
// VarInt Encoding
// ============================================================================

/// Encodes a u64 as a variable-length integer.
///
/// Returns the number of bytes written.
#[inline]
pub fn encode_varint(value: u64, output: &mut Vec<u8>) -> usize {
    let mut v = value;
    let start_len = output.len();

    while v >= 0x80 {
        output.push((v as u8) | 0x80);
        v >>= 7;
    }
    output.push(v as u8);

    output.len() - start_len
}

/// Encodes a u64 as a variable-length integer to a writer.
#[inline]
pub fn write_varint<W: Write>(value: u64, writer: &mut W) -> std::io::Result<usize> {
    let mut v = value;
    let mut count = 0;

    while v >= 0x80 {
        writer.write_all(&[(v as u8) | 0x80])?;
        v >>= 7;
        count += 1;
    }
    writer.write_all(&[v as u8])?;
    count += 1;

    Ok(count)
}

/// Decodes a variable-length integer from a byte slice.
///
/// Returns the value and the number of bytes consumed.
#[inline]
pub fn decode_varint(data: &[u8], offset: &mut usize) -> VbcResult<u64> {
    let mut result: u64 = 0;
    let mut shift: u32 = 0;
    let start = *offset;

    loop {
        if *offset >= data.len() {
            return Err(VbcError::eof(*offset, 1));
        }

        let byte = data[*offset];
        *offset += 1;

        // At shift=63 only bit 0 of the payload is meaningful — bits
        // 1..6 represent positions 64..69 of the conceptual u70, which
        // are NOT representable in u64. The naive `result |= (...) << 63`
        // silently drops those bits via Rust's shift-out-of-range
        // semantics, accepting adversarial varint encodings that
        // smuggle invalid u64 values. Mirrors the protobuf
        // `read_varint` Google-reference fix landed in
        // `core/protobuf/wire.vr`.
        if shift == 63 && (byte & 0x7E) != 0 {
            return Err(VbcError::VarIntOverflow { offset: start });
        }

        // Add 7 bits to result
        result |= ((byte & 0x7F) as u64) << shift;

        // Check continuation bit
        if byte & 0x80 == 0 {
            return Ok(result);
        }

        shift += 7;
        if shift >= 64 {
            return Err(VbcError::VarIntOverflow { offset: start });
        }
    }
}

/// Decodes a variable-length integer from a reader.
#[inline]
pub fn read_varint<R: Read>(reader: &mut R) -> std::io::Result<u64> {
    let mut result: u64 = 0;
    let mut shift: u32 = 0;
    let mut byte = [0u8; 1];

    loop {
        reader.read_exact(&mut byte)?;

        // Same bits-1..6-of-byte[9] truncation defense as
        // `decode_varint` above — adversarial encodings claiming a
        // value past u64::MAX must be rejected.
        if shift == 63 && (byte[0] & 0x7E) != 0 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "VarInt overflow: byte[9] bits 1..6 must be zero for u64",
            ));
        }

        result |= ((byte[0] & 0x7F) as u64) << shift;

        if byte[0] & 0x80 == 0 {
            return Ok(result);
        }

        shift += 7;
        if shift >= 64 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "VarInt overflow",
            ));
        }
    }
}

// ============================================================================
// Signed VarInt Encoding (ZigZag)
// ============================================================================

/// Encodes a signed i64 using ZigZag encoding + VarInt.
///
/// ZigZag maps signed integers to unsigned:
/// - 0 -> 0, -1 -> 1, 1 -> 2, -2 -> 3, 2 -> 4, ...
#[inline]
pub fn encode_signed_varint(value: i64, output: &mut Vec<u8>) -> usize {
    let zigzag = ((value << 1) ^ (value >> 63)) as u64;
    encode_varint(zigzag, output)
}

/// Decodes a signed VarInt using ZigZag decoding.
#[inline]
pub fn decode_signed_varint(data: &[u8], offset: &mut usize) -> VbcResult<i64> {
    let zigzag = decode_varint(data, offset)?;
    Ok(((zigzag >> 1) as i64) ^ (-((zigzag & 1) as i64)))
}

// ============================================================================
// Fixed-Width Encoding
// ============================================================================

#[inline]
fn decode_fixed<const N: usize>(data: &[u8], offset: &mut usize) -> VbcResult<[u8; N]> {
    let bytes = data
        .get(*offset..)
        .and_then(|tail| tail.first_chunk::<N>())
        .ok_or_else(|| VbcError::eof(*offset, N))?;
    *offset += N;
    Ok(*bytes)
}

/// Encodes a u16 in little-endian.
#[inline]
pub fn encode_u16(value: u16, output: &mut Vec<u8>) {
    output.extend_from_slice(&value.to_le_bytes());
}

/// Decodes a u16 in little-endian.
#[inline]
pub fn decode_u16(data: &[u8], offset: &mut usize) -> VbcResult<u16> {
    Ok(u16::from_le_bytes(decode_fixed(data, offset)?))
}

/// Encodes a u32 in little-endian.
#[inline]
pub fn encode_u32(value: u32, output: &mut Vec<u8>) {
    output.extend_from_slice(&value.to_le_bytes());
}

/// Decodes a u32 in little-endian.
#[inline]
pub fn decode_u32(data: &[u8], offset: &mut usize) -> VbcResult<u32> {
    Ok(u32::from_le_bytes(decode_fixed(data, offset)?))
}

/// Encodes a u64 in little-endian.
#[inline]
pub fn encode_u64(value: u64, output: &mut Vec<u8>) {
    output.extend_from_slice(&value.to_le_bytes());
}

/// Decodes a u64 in little-endian.
#[inline]
pub fn decode_u64(data: &[u8], offset: &mut usize) -> VbcResult<u64> {
    Ok(u64::from_le_bytes(decode_fixed(data, offset)?))
}

/// Encodes an i64 in little-endian.
#[inline]
pub fn encode_i64(value: i64, output: &mut Vec<u8>) {
    output.extend_from_slice(&value.to_le_bytes());
}

/// Decodes an i64 in little-endian.
#[inline]
pub fn decode_i64(data: &[u8], offset: &mut usize) -> VbcResult<i64> {
    Ok(i64::from_le_bytes(decode_fixed(data, offset)?))
}

/// Encodes an f64 in little-endian.
#[inline]
pub fn encode_f64(value: f64, output: &mut Vec<u8>) {
    output.extend_from_slice(&value.to_le_bytes());
}

/// Decodes an f64 in little-endian.
#[inline]
pub fn decode_f64(data: &[u8], offset: &mut usize) -> VbcResult<f64> {
    Ok(f64::from_le_bytes(decode_fixed(data, offset)?))
}

/// Decodes an f32 in little-endian.
#[inline]
pub fn decode_f32(data: &[u8], offset: &mut usize) -> VbcResult<f32> {
    Ok(f32::from_le_bytes(decode_fixed(data, offset)?))
}

/// Decodes a single byte.
#[inline]
pub fn decode_u8(data: &[u8], offset: &mut usize) -> VbcResult<u8> {
    if *offset >= data.len() {
        return Err(VbcError::eof(*offset, 1));
    }
    let byte = data[*offset];
    *offset += 1;
    Ok(byte)
}

// ============================================================================
// Register Encoding
// ============================================================================

/// Encodes a register reference.
///
/// - r0-r127: Single byte (0x00-0x7F)
/// - r128-r16383: Two bytes (0x80 | high7, low8)
#[inline]
pub fn encode_reg(reg: Reg, output: &mut Vec<u8>) {
    if reg.0 < 128 {
        output.push(reg.0 as u8);
    } else {
        output.push(0x80 | ((reg.0 >> 8) as u8));
        output.push(reg.0 as u8);
    }
}

/// Decodes a register reference.
#[inline]
pub fn decode_reg(data: &[u8], offset: &mut usize) -> VbcResult<Reg> {
    let byte = decode_u8(data, offset)?;
    if byte & 0x80 == 0 {
        Ok(Reg(byte as u16))
    } else {
        let high = ((byte & 0x7F) as u16) << 8;
        let low = decode_u8(data, offset)? as u16;
        Ok(Reg(high | low))
    }
}

/// Both the archive decoder and the interpreter pass the exact end of the
/// enclosing tensor operation. A register can occupy one or two bytes.
fn decode_tensor_register(bytes: &[u8], cursor: &mut usize, operation: &str) -> VbcResult<Reg> {
    let start = *cursor;
    let reg = decode_reg(bytes, cursor).map_err(|_| VbcError::InvalidInstructionEncoding {
        offset: start,
        reason: format!("missing tensor {operation} register"),
    })?;
    if reg.0 > Reg::MAX || *cursor - start != reg_size(reg) {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: start,
            reason: format!("invalid tensor {operation} register"),
        });
    }
    Ok(reg)
}

/// Register layout of the two existing RDMA carriers. TensorExtended
/// always prefixes the destination slot, even for a unit result. The
/// older ML envelope does not carry an actor or a write destination.
#[derive(Clone, Copy)]
pub(crate) struct RdmaLayout {
    pub operation: &'static str,
    pub registers: usize,
}
impl RdmaLayout {
    pub fn tensor(op: crate::instruction::TensorSubOpcode) -> Option<Self> {
        use crate::instruction::TensorSubOpcode as T;
        let registers = match op {
            T::RdmaCreateRef | T::RdmaWrite => 3,
            T::RdmaFetch | T::RdmaCheckValid => 2,
            _ => return None,
        };
        Some(Self {
            operation: op.mnemonic(),
            registers,
        })
    }

    pub fn ml(op: crate::instruction::MlSubOpcode) -> Self {
        Self {
            operation: op.mnemonic(),
            registers: 2,
        }
    }

    /// Return the highest register so the VM can check the current frame
    /// without reading a value or interpreting a reference as a handle.
    pub fn decode(self, bytes: &[u8], cursor: &mut usize) -> VbcResult<u16> {
        let mut highest = 0;
        for _ in 0..self.registers {
            let reg = decode_tensor_register(bytes, cursor, self.operation)?;
            highest = highest.max(reg.0);
        }
        if *cursor != bytes.len() {
            return Err(VbcError::InvalidInstructionEncoding {
                offset: *cursor,
                reason: format!(
                    "{} expects {} register operands",
                    self.operation, self.registers
                ),
            });
        }
        Ok(highest)
    }
}

fn decode_tensor_registers<const N: usize>(
    bytes: &[u8],
    cursor: &mut usize,
    operation: &str,
) -> VbcResult<[Reg; N]> {
    let mut registers = [Reg(0); N];
    for reg in &mut registers {
        *reg = decode_tensor_register(bytes, cursor, operation)?;
    }
    if *cursor != bytes.len() {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: *cursor,
            reason: format!("unexpected trailing tensor {operation} operands"),
        });
    }
    Ok(registers)
}

/// Read exactly the destination, tensor storage and flat index of TENSOR_GET_SCALAR.
pub fn decode_tensor_scalar_operands(bytes: &[u8], cursor: &mut usize) -> VbcResult<[Reg; 3]> {
    decode_tensor_registers(bytes, cursor, "scalar")
}

/// Registry ranges carry five registers: destination, start, end, step or count, and device.
pub fn decode_tensor_range_operands(bytes: &[u8], cursor: &mut usize) -> VbcResult<[Reg; 5]> {
    decode_tensor_registers(bytes, cursor, "range")
}

/// All three modes produce a storage handle. Whole reduction has no axis register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TensorReductionOperands {
    /// Register receiving rank-preserving or reduced tensor storage.
    pub dst: Reg,
    /// Input storage handle.
    pub storage: Reg,
    /// Register containing the reduction operation code.
    pub operation: Reg,
    /// Axis register, absent for all-elements reduction.
    pub axis: Option<Reg>,
    /// Retain a reduced axis with extent one.
    pub keep: bool,
}

/// Decode the mode byte after the full variable-width destination.
pub fn decode_tensor_reduction_operands(bytes: &[u8], cursor: &mut usize) -> VbcResult<TensorReductionOperands> {
    let register = |cursor: &mut usize| decode_tensor_register(bytes, cursor, "reduction");
    let dst = register(cursor)?;
    let mode = decode_u8(bytes, cursor).map_err(|_| VbcError::InvalidInstructionEncoding {
        offset: *cursor,
        reason: "missing tensor reduction mode".into(),
    })?;
    if mode > 2 {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: *cursor - 1,
            reason: "unknown tensor reduction mode".into(),
        });
    }
    let storage = register(cursor)?;
    let operation = register(cursor)?;
    let axis = if mode == 1 { None } else { Some(register(cursor)?) };
    if *cursor != bytes.len() {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: *cursor,
            reason: "unexpected trailing tensor reduction operands".into(),
        });
    }
    Ok(TensorReductionOperands { dst, storage, operation, axis, keep: mode == 2 })
}

fn canonical_register(bytes: &[u8], cursor: &mut usize, operation: &str) -> VbcResult<Reg> {
    let start = *cursor;
    let register = decode_reg(bytes, cursor)?;
    if register.0 > Reg::MAX || *cursor - start != reg_size(register) {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: start,
            reason: format!("invalid {operation} register"),
        });
    }
    Ok(register)
}

fn canonical_register_prefix<const N: usize>(
    bytes: &[u8], operation: &str,
) -> VbcResult<([Reg; N], usize)> {
    let mut cursor = 0;
    let mut registers = [Reg(0); N];
    for register in &mut registers {
        *register = canonical_register(bytes, &mut cursor, operation)?;
    }
    Ok((registers, cursor))
}

/// Invalid register encoding, operand suffix or slot layout in a map operation.
#[derive(Debug)]
pub enum MapProbeError {
    /// A register or embedded type failed to decode.
    Register {
        /// Byte offset of the invalid operand.
        start: usize,
        /// Original decoding error.
        error: VbcError,
    },
    /// Missing or trailing immediate bytes.
    Immediates {
        /// Byte offset where the expected payload diverged.
        start: usize,
    },
    /// The slot size or a field offset violates the storage layout.
    Layout(verum_common::Text),
}

/// Decode the complete MapProbeHash payload. Visit each register in wire order so
/// the archive validator retains bounds diagnostics even for a malformed suffix.
pub fn decode_map_probe(
    bytes: &[u8],
    mut cursor: usize,
    mut visit: impl FnMut(Reg),
) -> Result<([Reg; 5], usize, usize), MapProbeError> {
    let mut registers = [Reg(0); 5];
    for register in &mut registers {
        let start = cursor;
        *register = canonical_register(bytes, &mut cursor, "MapProbeHash")
            .map_err(|error| MapProbeError::Register { start, error })?;
        visit(*register);
    }
    let &[slot_size, hash_offset] = &bytes[cursor..] else {
        return Err(MapProbeError::Immediates { start: cursor });
    };
    let (slot_size, hash_offset) = (usize::from(slot_size), usize::from(hash_offset));
    if slot_size < 8 || slot_size % 8 != 0 || hash_offset % 8 != 0 || hash_offset + 8 > slot_size {
        return Err(MapProbeError::Layout(format!(
            "MapProbeHash invalid slot layout: slot_size={slot_size} hash_offset={hash_offset}"
        ).into()));
    }
    Ok((registers, slot_size, hash_offset))
}

/// Decode `MemSubOpcode::MapProbeKey` (0x3D, VBC 2.167):
/// `[dst, entries, cap, start_probed, target_hash, key, slot_size: u8, hash_offset: u8, key_offset: u8, key_type: TypeRef]`.
pub fn decode_map_probe_key(
    bytes: &[u8],
    mut cursor: usize,
    mut visit: impl FnMut(Reg),
) -> Result<([Reg; 6], usize, usize, usize, crate::types::TypeRef), MapProbeError> {
    let mut registers = [Reg(0); 6];
    for register in &mut registers {
        let start = cursor;
        *register = canonical_register(bytes, &mut cursor, "MapProbeKey")
            .map_err(|error| MapProbeError::Register { start, error })?;
        visit(*register);
    }
    if bytes.len().saturating_sub(cursor) < 4 {
        return Err(MapProbeError::Immediates { start: cursor });
    }
    let slot_size = usize::from(bytes[cursor]);
    let hash_offset = usize::from(bytes[cursor + 1]);
    let key_offset = usize::from(bytes[cursor + 2]);
    cursor += 3;
    if slot_size < 16
        || slot_size % 8 != 0
        || hash_offset % 8 != 0
        || hash_offset + 8 > slot_size
        || key_offset % 8 != 0
        || key_offset + 8 > slot_size
        || hash_offset == key_offset
    {
        return Err(MapProbeError::Layout(format!(
            "MapProbeKey invalid slot layout: slot_size={slot_size} hash_offset={hash_offset} key_offset={key_offset}"
        ).into()));
    }
    let ty_start = cursor;
    let key_type = crate::bytecode::decode_type_ref(bytes, &mut cursor)
        .map_err(|error| MapProbeError::Register { start: ty_start, error })?;
    if cursor != bytes.len() {
        return Err(MapProbeError::Immediates { start: cursor });
    }
    Ok((registers, slot_size, hash_offset, key_offset, key_type))
}

/// Decode `MemSubOpcode::MapReadValue` (0x3E) or `MapReplaceValue` (0x3F) (VBC 2.167):
/// `[reg_0..reg_N, slot_size: u8, value_offset: u8]`.
pub(crate) fn decode_map_slot_value<const N: usize>(
    bytes: &[u8],
    mut cursor: usize,
    op_name: &'static str,
    mut visit: impl FnMut(Reg),
) -> Result<([Reg; N], usize, usize), MapProbeError> {
    let mut registers = [Reg(0); N];
    for register in &mut registers {
        let start = cursor;
        *register = canonical_register(bytes, &mut cursor, op_name)
            .map_err(|error| MapProbeError::Register { start, error })?;
        visit(*register);
    }
    let &[slot_size, value_offset] = &bytes[cursor..] else {
        return Err(MapProbeError::Immediates { start: cursor });
    };
    let (slot_size, value_offset) = (usize::from(slot_size), usize::from(value_offset));
    if slot_size < 8
        || slot_size % 8 != 0
        || value_offset % 8 != 0
        || value_offset + 8 > slot_size
    {
        return Err(MapProbeError::Layout(format!(
            "{op_name} invalid slot layout: slot_size={slot_size} value_offset={value_offset}"
        ).into()));
    }
    Ok((registers, slot_size, value_offset))
}

/// Decode the canonical destination and source of an arithmetic conversion.
/// The caller supplies just the operand envelope and owns its immediate suffix.
pub fn decode_conversion_registers(bytes: &[u8]) -> VbcResult<(Reg, Reg, &[u8])> {
    let ([dst, src], cursor) = canonical_register_prefix(bytes, "conversion")?;
    Ok((dst, src, &bytes[cursor..]))
}

/// A fixed register-only envelope must be canonical and have no suffix.
pub(crate) fn decode_exact_registers<const N: usize>(
    operands: &[u8], label: &str,
) -> VbcResult<[Reg; N]> {
    let (registers, cursor) = canonical_register_prefix(operands, label)?;
    if cursor != operands.len() {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: cursor,
            reason: format!("unexpected trailing {label} operands"),
        });
    }
    Ok(registers)
}

/// Decode the complete AppendReserved envelope: Unit destination, exclusive
/// Text receiver and borrowed source. The caller checks the current frame.
pub fn decode_text_append(operands: &[u8]) -> VbcResult<[Reg; 3]> {
    decode_exact_registers(operands, "Text append")
}

/// Decode the complete TextExtended.Slice envelope: `[dst, text, start, end]`.
pub fn decode_text_slice(operands: &[u8]) -> VbcResult<[Reg; 4]> {
    decode_exact_registers(operands, "Text slice")
}

/// Decode a complete 3-register TextExtended envelope (`HasPrefix`, `HasSuffix`, `Trim`, `Split`, `Eq`, `Cmp`):
/// `[dst, text, operand]`.
pub fn decode_text_ternary(operands: &[u8], label: &str) -> VbcResult<[Reg; 3]> {
    decode_exact_registers(operands, label)
}

/// Decode a complete 2-register TextExtended envelope (`FxHash`): `[dst, text]`.
pub fn decode_text_binary(operands: &[u8], label: &str) -> VbcResult<[Reg; 2]> {
    decode_exact_registers(operands, label)
}

/// Decode the entire integer extension envelope, including both widths.
/// Equal widths normalize the source payload in its 64-bit register.
pub fn decode_integer_extension(bytes: &[u8]) -> VbcResult<(Reg, Reg, u8, u8)> {
    let (dst, src, widths) = decode_conversion_registers(bytes)?;
    let offset = bytes.len() - widths.len();
    let &[from, to] = widths else {
        return Err(VbcError::InvalidInstructionEncoding {
            offset,
            reason: "integer extension requires exactly two widths".into(),
        });
    };
    if !matches!(from, 8 | 16 | 32 | 64) || !matches!(to, 8 | 16 | 32 | 64) || from > to {
        return Err(VbcError::InvalidInstructionEncoding {
            offset,
            reason: "invalid integer extension widths".into(),
        });
    }
    Ok((dst, src, from, to))
}

/// Decode the complete ToRawPtr envelope. The optional third register
/// supplies the scalar layout, never a second source of pointer provenance.
pub fn decode_raw_pointer_operands(data: &[u8]) -> VbcResult<(Reg, Reg, verum_common::Maybe<Reg>)> {
    let mut cursor = 0;
    let dst = decode_reg(data, &mut cursor)?;
    let src = decode_reg(data, &mut cursor)?;
    let layout = if cursor < data.len() {
        Some(decode_reg(data, &mut cursor)?)
    } else {
        None
    };
    if cursor != data.len() {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: cursor,
            reason: "unexpected ToRawPtr operands".into(),
        });
    }
    Ok((dst, src, layout))
}

/// Decode a complete descriptor wait payload before observing the descriptor.
/// Only the shortest register encoding is valid, including for the destination.
pub fn decode_io_wait_operands(data: &[u8]) -> VbcResult<[Reg; 3]> {
    let mut cursor = 0;
    let mut registers = [Reg(0); 3];
    for reg in &mut registers {
        let start = cursor;
        *reg = decode_reg(data, &mut cursor)?;
        if reg.0 > Reg::MAX || cursor - start != reg_size(*reg) {
            return Err(VbcError::InvalidInstructionEncoding {
                offset: start,
                reason: "invalid descriptor wait register".into(),
            });
        }
    }
    if cursor != data.len() {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: cursor,
            reason: "unexpected descriptor wait operands".into(),
        });
    }
    Ok(registers)
}

/// RDTSCP has one canonical destination register and no input operands.
/// Both the archive validator and the interpreter supply the envelope end.
pub fn decode_rdtscp(data: &[u8], offset: &mut usize) -> VbcResult<Reg> {
    decode_single_destination(data, offset, "RDTSCP")
}

/// Exact SysExtended envelope: Text destination and UInt32 function ID register.
pub fn decode_disassembly(data: &[u8], cursor: &mut usize) -> VbcResult<[Reg; 2]> {
    let mut registers = [Reg(0); 2];
    for reg in &mut registers {
        let start = *cursor;
        *reg = decode_reg(data, cursor)?;
        if reg.0 > Reg::MAX || *cursor - start != reg_size(*reg) {
            return Err(VbcError::InvalidInstructionEncoding {
                offset: start,
                reason: "invalid DEBUG_DISASSEMBLE register".into(),
            });
        }
    }
    if *cursor != data.len() {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: *cursor,
            reason: "trailing DEBUG_DISASSEMBLE operands".into(),
        });
    }
    Ok(registers)
}

/// The snapshot is a single tuple value written to one destination.
pub fn decode_cbgr_stats_destination(data: &[u8], offset: &mut usize) -> VbcResult<Reg> {
    decode_single_destination(data, offset, "CBGR_GET_STATS")
}

/// Both instruction counter operations write exactly one destination register.
pub fn decode_instruction_counter_destination(data: &[u8], offset: &mut usize) -> VbcResult<Reg> {
    decode_single_destination(data, offset, "instruction counter")
}

fn decode_single_destination(data: &[u8], offset: &mut usize, operation: &str) -> VbcResult<Reg> {
    let start = *offset;
    let dst = decode_reg(data, offset)?;
    if *offset != data.len() || *offset - start != reg_size(dst) || dst.0 > Reg::MAX {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: start, reason: format!("invalid {operation} destination"),
        });
    }
    Ok(dst)
}

/// A registration payload is exactly [destination, primal, VJP].
/// Callers must bound the input by the end of the ML envelope.
pub(crate) fn decode_grad_custom(bytes: &[u8], cursor: &mut usize) -> VbcResult<[Reg; 3]> {
    let mut registers = [Reg(0); 3];
    for reg in &mut registers {
        let start = *cursor;
        *reg = decode_reg(bytes, cursor)?;
        if reg.0 > Reg::MAX || *cursor - start != reg_size(*reg) {
            return Err(VbcError::InvalidInstructionEncoding {
                offset: start,
                reason: "invalid GRAD_CUSTOM register".into(),
            });
        }
    }
    if *cursor != bytes.len() {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: *cursor,
            reason: "GRAD_CUSTOM requires one destination and two input registers".into(),
        });
    }
    Ok(registers)
}

/// Decode the full operand envelope for a seeded forward scope or its result.
pub fn decode_jvp_registers(data: &[u8]) -> VbcResult<[Reg; 3]> {
    use crate::instruction::MlSubOpcode;
    if !matches!(data.first().copied().and_then(MlSubOpcode::from_byte),
        Some(MlSubOpcode::JvpSeed | MlSubOpcode::JvpFinish)) {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: 0, reason: "expected a seeded forward-mode operation".into(),
        });
    }
    let mut cursor = 1;
    let payload = decode_payload_range(data, &mut cursor)?;
    let operands = &data[payload];
    let mut offset = 0;
    let registers = [
        decode_reg(operands, &mut offset)?,
        decode_reg(operands, &mut offset)?,
        decode_reg(operands, &mut offset)?,
    ];
    if offset != operands.len() || cursor != data.len() || registers.iter().any(|reg| reg.0 > Reg::MAX) {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: cursor,
            reason: "a forward-mode operation requires a destination and two input registers".into(),
        });
    }
    Ok(registers)
}

/// The recording guard operations share the ML envelope, with at most one source operand.
pub fn decode_grad_guard(data: &[u8]) -> VbcResult<(crate::instruction::MlSubOpcode, Reg, Option<Reg>)> {
    use crate::instruction::MlSubOpcode::{self, GradScopeInference, GradScopePop, GradScopePush};
    let invalid = || VbcError::InvalidInstructionEncoding { offset: 0, reason: "invalid gradient recording guard operands".into() };
    let op = data.first().and_then(|b| MlSubOpcode::from_byte(*b)).ok_or_else(invalid)?;
    let mut cursor = 1;
    let range = decode_payload_range(data, &mut cursor)?;
    let operands = &data[range];
    let mut offset = 0;
    let dst = decode_reg(operands, &mut offset)?;
    let src = match op {
        GradScopePush | GradScopePop => Some(decode_reg(operands, &mut offset)?),
        GradScopeInference => None,
        _ => return Err(invalid()),
    };
    if offset != operands.len() || cursor != data.len() || dst.0 > Reg::MAX || src.is_some_and(|r| r.0 > Reg::MAX) {
        return Err(invalid());
    }
    Ok((op, dst, src))
}

/// Ordered destination, scope or point, and optional scalar result of a Hessian operation.
pub fn decode_hessian_operands(data: &[u8]) -> VbcResult<(Reg, Reg, Option<Reg>, Option<Reg>)> {
    use crate::instruction::MlSubOpcode;
    let invalid = || VbcError::InvalidInstructionEncoding {
        offset: 0,
        reason: "invalid vector Hessian operands".into(),
    };
    let op = data
        .first()
        .and_then(|v| MlSubOpcode::from_byte(*v))
        .ok_or_else(invalid)?;
    let mut pos = 1;
    let bytes = &data[decode_payload_range(data, &mut pos)?];
    let mut offset = 0;
    let dst = decode_reg(bytes, &mut offset)?;
    let first = decode_reg(bytes, &mut offset)?;
    let output = match op {
        MlSubOpcode::HessianBegin => None,
        MlSubOpcode::HessianFinish | MlSubOpcode::HessianProduct => {
            Some(decode_reg(bytes, &mut offset)?)
        }
        _ => return Err(invalid()),
    };
    let direction = if op == MlSubOpcode::HessianProduct {
        Some(decode_reg(bytes, &mut offset)?)
    } else {
        None
    };
    if pos != data.len()
        || offset != bytes.len()
        || [Some(dst), Some(first), output, direction]
            .into_iter()
            .flatten()
            .any(|r| r.0 > Reg::MAX)
    {
        return Err(invalid());
    }
    Ok((dst, first, output, direction))
}

/// Eight little-endian 32-bit words each for the scalar and u-coordinate.
pub const X25519_INPUT_WORDS: usize = 16;

/// Decode the destination followed by the scalar and coordinate word registers.
/// Reject out-of-range register indices and trailing bytes in the operand envelope.
pub fn decode_x25519_operands(data: &[u8], cursor: &mut usize) -> VbcResult<(Reg, [Reg; X25519_INPUT_WORDS])> {
    let dest = decode_reg(data, cursor)?;
    let mut words = [Reg(0); X25519_INPUT_WORDS];
    for word in &mut words {
        *word = decode_reg(data, cursor)?;
    }
    if *cursor != data.len() || dest.0 > Reg::MAX || words.iter().any(|reg| reg.0 > Reg::MAX) {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: *cursor, reason: "X25519 requires a destination and sixteen word registers".into(),
        });
    }
    Ok((dest, words))
}

/// Decode the complete operand envelope shared by positional and named record
/// projections. Their selector follows two independently sized registers.
pub fn decode_record_field_projection(
    data: &[u8],
    cursor: &mut usize,
) -> VbcResult<([Reg; 2], u32)> {
    let registers = [decode_reg(data, cursor)?, decode_reg(data, cursor)?];
    Ok((registers, decode_record_field_selector(data, cursor)?))
}

/// Physical storage described by a field-address instruction. Older modules
/// omitted the storage byte and did not publish a typed slot to native callers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldAddressStorage {
    /// No storage tag was encoded. Use the managed offset without a typed slot witness.
    Legacy,
    /// Tag zero places the field at the slot offset after the object header.
    Managed,
    /// Tag one measures the slot offset directly from the raw record base.
    Headerless,
    /// Byte offset in an external C record, alongside the managed slot offset.
    Foreign(u32),
}

/// The two registers use independent variable-length encodings.
pub fn decode_field_address(
    data: &[u8], cursor: &mut usize,
) -> VbcResult<([Reg; 2], u16, FieldAddressStorage)> {
    let regs = [decode_reg(data, cursor)?, decode_reg(data, cursor)?];
    let slot = decode_u16(data, cursor)?;
    let storage = match &data[*cursor..] {
        [] => FieldAddressStorage::Legacy,
        [0] => FieldAddressStorage::Managed,
        [1] => FieldAddressStorage::Headerless,
        [2, a, b, c, d] => FieldAddressStorage::Foreign(u32::from_le_bytes([*a, *b, *c, *d])),
        _ => return Err(VbcError::InvalidInstructionEncoding {
            offset: *cursor, reason: "invalid record field address storage".into(),
        }),
    };
    *cursor = data.len();
    Ok((regs, slot, storage))
}

/// Preserve the storage identity even when a foreign and managed offset coincide.
pub fn encode_field_address(
    dst: Reg, receiver: Reg, slot: u16, storage: FieldAddressStorage,
) -> Vec<u8> {
    let mut operands = Vec::new();
    encode_reg(dst, &mut operands);
    encode_reg(receiver, &mut operands);
    encode_u16(slot, &mut operands);
    match storage {
        FieldAddressStorage::Legacy => {}
        FieldAddressStorage::Managed => operands.push(0),
        FieldAddressStorage::Headerless => operands.push(1),
        FieldAddressStorage::Foreign(offset) => {
            operands.push(2);
            encode_u32(offset, &mut operands);
        }
    }
    operands
}

/// The byte offset belongs to the external record, and the slot belongs to its
/// managed representation. The scalar type determines the size and conversion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ForeignScalarField {
    /// Byte offset in the managed record's Value slots.
    pub slot: u16,
    /// Byte offset in the native record.
    pub offset: u32,
    /// ABI storage used for the scalar.
    pub kind: crate::module::CType,
    /// A Unicode scalar and a UInt32 share ABI storage.
    pub is_char: bool,
}

impl ForeignScalarField {
    #[cfg(feature = "codegen")]
    pub(crate) fn load(self, dst: Reg, receiver: Reg) -> crate::instruction::Instruction {
        crate::instruction::Instruction::FfiExtended {
            sub_op: crate::instruction::SystemSubOpcode::StructFieldLoad.to_byte(),
            operands: self.encode(dst, receiver),
        }
    }

    #[cfg(feature = "codegen")]
    pub(crate) fn store(self, value: Reg, receiver: Reg) -> crate::instruction::Instruction {
        crate::instruction::Instruction::FfiExtended {
            sub_op: crate::instruction::SystemSubOpcode::StructFieldStore.to_byte(),
            operands: self.encode(value, receiver),
        }
    }

    /// Encode the value and receiver registers, both byte offsets and the ABI type.
    /// The tag's high bit distinguishes a Unicode scalar from an ordinary `U32`.
    pub fn encode(self, value: Reg, receiver: Reg) -> Vec<u8> {
        let mut bytes = Vec::new();
        encode_reg(value, &mut bytes);
        encode_reg(receiver, &mut bytes);
        encode_u16(self.slot, &mut bytes);
        encode_u32(self.offset, &mut bytes);
        bytes.push(self.kind as u8 | if self.is_char { 0x80 } else { 0 });
        bytes
    }

    /// Decode the complete field access, requiring an eight-byte-aligned managed
    /// slot and a supported ABI type. Only `U32` may carry the Unicode scalar flag.
    pub fn decode(data: &[u8], cursor: &mut usize) -> VbcResult<([Reg; 2], Self)> {
        use crate::module::CType::*;
        let regs = [decode_reg(data, cursor)?, decode_reg(data, cursor)?];
        let slot = decode_u16(data, cursor)?;
        let offset = decode_u32(data, cursor)?;
        let tag = decode_u8(data, cursor)?;
        let is_char = tag & 0x80 != 0;
        let kind = [I8, I16, I32, I64, U8, U16, U32, U64, F32, F64, Ptr, CStr,
                    Bool, Size, Ssize, StructPtr, ArrayPtr, FnPtr]
            .into_iter().find(|ty| *ty as u8 == tag & 0x7f)
            .filter(|&ty| (!is_char || ty == U32) && *cursor == data.len() && slot.is_multiple_of(8))
            .ok_or_else(|| VbcError::InvalidInstructionEncoding {
                offset: *cursor, reason: "invalid foreign scalar field operands".into(),
            })?;
        Ok((regs, Self { slot, offset, kind, is_char }))
    }
}

/// Name remapping keeps the original bytes of both registers and replaces the selector.
pub(crate) fn decode_record_field_selector(data: &[u8], cursor: &mut usize) -> VbcResult<u32> {
    let start = *cursor;
    let selector = u32::try_from(decode_varint(data, cursor)?)
        .map_err(|_| VbcError::InvalidInstructionEncoding {
            offset: start,
            reason: "record field selector exceeds u32".into(),
        })?;
    if *cursor != data.len() {
        return Err(VbcError::InvalidInstructionEncoding {
            offset: *cursor,
            reason: "trailing record field projection operands".into(),
        });
    }
    Ok(selector)
}

/// Operand order for packed-array memory instructions. Float tags occupy a
/// literal byte, never the first byte of a two-byte register.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PackedArrayLayout {
    /// Three registers and no format byte.
    Bytes,
    /// Destination, count, format byte, initial value.
    Allocation,
    /// Three registers followed by a possibly floating-point read format.
    Read,
    /// Three registers followed by an element stride.
    Access,
}

/// Decoded operands, in operation order, and their validated element format.
pub struct PackedArrayOperands {
    /// Includes the initial value for both allocation operations.
    pub regs: [Reg; 3],
    /// Width in bytes, with the high bit set for floating allocations and reads.
    pub format: u8,
}

impl PackedArrayLayout {
    /// Identify the wire format before consuming registers or immediates.
    pub fn for_subopcode(sub_op: u8) -> Option<Self> {
        use crate::instruction::MemSubOpcode::*;
        match crate::instruction::MemSubOpcode::from_byte(sub_op)? {
            NewByteArray | ByteArrayElementAddr | ByteArrayLoad | ByteArrayStore => {
                Some(Self::Bytes)
            }
            NewTypedArray => Some(Self::Allocation),
            TypedArrayLoad => Some(Self::Read),
            TypedArrayElementAddr | TypedArrayStore => Some(Self::Access),
            _ => None,
        }
    }

    /// Decode within the instruction's operand boundary and consume it exactly.
    pub fn decode(self, data: &[u8], cursor: &mut usize) -> VbcResult<PackedArrayOperands> {
        let first = decode_reg(data, cursor)?;
        let second = decode_reg(data, cursor)?;
        let mut format = 1;
        if self == Self::Allocation {
            format = decode_u8(data, cursor)?;
        }
        let third = decode_reg(data, cursor)?;
        if matches!(self, Self::Read | Self::Access) {
            format = decode_u8(data, cursor)?;
        }
        let valid_format = matches!(format, 1 | 2 | 4 | 8)
            || (matches!(self, Self::Allocation | Self::Read) && matches!(format, 0x84 | 0x88));
        if !valid_format {
            return Err(VbcError::InvalidInstructionEncoding {
                offset: *cursor,
                reason: format!("invalid packed array element format {format:#x} for {self:?}"),
            });
        }
        if *cursor != data.len() {
            return Err(VbcError::InvalidInstructionEncoding {
                offset: *cursor,
                reason: "trailing packed array operands".into(),
            });
        }
        Ok(PackedArrayOperands {
            regs: [first, second, third],
            format,
        })
    }
}

/// Upper bound on a sequence borrow's authority. Earlier operands without
/// a mode inherit their source rights. A shared borrow narrows at issuance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionAccess {
    /// Preserve the source's authority.
    Inherit,
    /// Request a shared, read-only view.
    Shared,
}

impl ProjectionAccess {
    /// Select the bound of a source-level borrow.
    pub fn for_borrow(mutable: bool) -> Self {
        if mutable { Self::Inherit } else { Self::Shared }
    }

    /// Narrow the incoming authority without introducing new rights.
    pub fn restrict(self, source: crate::value::Capabilities) -> crate::value::Capabilities {
        match self {
            Self::Inherit => source,
            Self::Shared => source.intersect(&crate::value::Capabilities::READ_ONLY),
        }
    }

    /// Append the optional access operand to an indexed projection.
    pub fn encode(self, output: &mut Vec<u8>) {
        if self == Self::Shared { output.push(1); }
    }

    fn decode(data: &[u8], offset: &mut usize) -> VbcResult<Self> {
        if *offset == data.len() { return Ok(Self::Inherit); }
        let start = *offset;
        if decode_u8(data, offset)? == 1 && *offset == data.len() {
            Ok(Self::Shared)
        } else {
            Err(VbcError::InvalidInstructionEncoding {
                offset: start, reason: "invalid sequence projection access".into(),
            })
        }
    }
}

/// Access and physical stride follow the registers in a range projection.
/// A stride of zero selects the receiver's layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SliceProjectionLayout {
    /// Byte distance between successive elements, or zero to use the receiver's layout.
    pub stride: u16,
    /// Upper bound on the permissions of the projected range.
    pub access: ProjectionAccess,
}

impl SliceProjectionLayout {
    /// Append the optional layout to an encoded range projection.
    pub fn encode(self, output: &mut Vec<u8>) {
        if self.stride != 0 || self.access == ProjectionAccess::Shared {
            encode_reg(Reg(self.stride), output);
        }
        self.access.encode(output);
    }

    /// Decode the range's registers and layout within its instruction envelope.
    pub fn decode(data: &[u8], cursor: &mut usize) -> VbcResult<([Reg; 4], Self)> {
        let registers = [decode_reg(data, cursor)?, decode_reg(data, cursor)?,
            decode_reg(data, cursor)?, decode_reg(data, cursor)?];
        let stride = if *cursor < data.len() { decode_reg(data, cursor)?.0 } else { 0 };
        let access = ProjectionAccess::decode(data, cursor)?;
        Ok((registers, Self { stride, access }))
    }
}

/// Indexed borrows distinguish a writable place from older images that
/// inherited authority without recording the source borrow's mutability.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElementProjectionAccess {
    /// Preserve the source permissions when the legacy operands omit an access tag.
    Inherit,
    /// Limit the resulting borrow to read access.
    Shared,
    /// Request a writable place subject to the source's existing permissions.
    Mutable,
}

impl ElementProjectionAccess {
    /// Select the explicit access tag corresponding to a source-level borrow.
    pub fn for_borrow(mutable: bool) -> Self {
        if mutable { Self::Mutable } else { Self::Shared }
    }

    /// Append tag 1 for a shared borrow, 2 for a mutable borrow, or no byte for inheritance.
    pub fn encode(self, output: &mut Vec<u8>) {
        match self {
            Self::Inherit => {}
            Self::Shared => output.push(1),
            Self::Mutable => output.push(2),
        }
    }

    /// Intersect shared borrows with read-only access. All other modes preserve source rights.
    pub fn restrict(self, source: crate::value::Capabilities) -> crate::value::Capabilities {
        if self == Self::Shared {
            ProjectionAccess::Shared.restrict(source)
        } else {
            source
        }
    }
}

/// Decode the selected indexed place within its instruction envelope.
pub fn decode_element_projection(
    data: &[u8],
    cursor: &mut usize,
) -> VbcResult<([Reg; 3], ElementProjectionAccess)> {
    let registers = [
        decode_reg(data, cursor)?,
        decode_reg(data, cursor)?,
        decode_reg(data, cursor)?,
    ];
    let access = match &data[*cursor..] {
        [] => ElementProjectionAccess::Inherit,
        [1] => ElementProjectionAccess::Shared,
        [2] => ElementProjectionAccess::Mutable,
        _ => return Err(VbcError::InvalidInstructionEncoding {
            offset: *cursor,
            reason: "invalid indexed element access".into(),
        }),
    };
    *cursor = data.len();
    Ok((registers, access))
}

/// Operands of a raw slice view. Both VBC producers and both execution tiers
/// use the same register encoding and element-stride domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RawSliceOperands {
    /// Register that receives the resulting slice view.
    pub dst: Reg,
    /// Register holding the base address of the element storage.
    pub ptr: Reg,
    /// Register holding the number of elements in the view.
    pub len: Reg,
    stride: u8,
}

impl RawSliceOperands {
    /// Construct a view descriptor for a byte stride of 1, 2, 4 or 8.
    /// Other strides have no raw-slice encoding.
    pub fn new(dst: Reg, ptr: Reg, len: Reg, stride: u8) -> Option<Self> {
        matches!(stride, 1 | 2 | 4 | 8).then_some(Self { dst, ptr, len, stride })
    }

    /// Return the validated byte distance between adjacent elements.
    pub fn stride(self) -> u8 {
        self.stride
    }

    /// Build `RefSliceRaw` with three variable-length registers followed by the stride byte.
    pub fn instruction(self) -> crate::Instruction {
        let mut operands = Vec::with_capacity(7);
        for register in [self.dst, self.ptr, self.len] {
            encode_reg(register, &mut operands);
        }
        operands.push(self.stride);
        crate::Instruction::CbgrExtended {
            sub_op: crate::instruction::CbgrSubOpcode::RefSliceRaw as u8,
            operands,
        }
    }

    /// `data` ends at the extended instruction's declared operand boundary.
    pub fn decode(data: &[u8], cursor: &mut usize) -> VbcResult<Self> {
        let dst = decode_reg(data, cursor)?;
        let ptr = decode_reg(data, cursor)?;
        let len = decode_reg(data, cursor)?;
        let offset = *cursor;
        let stride = decode_u8(data, cursor)?;
        let operands = Self::new(dst, ptr, len, stride).ok_or_else(|| VbcError::InvalidInstructionEncoding {
            offset, reason: format!("invalid raw slice element stride {stride}"),
        })?;
        if *cursor != data.len() {
            return Err(VbcError::InvalidInstructionEncoding {
                offset: *cursor, reason: "trailing raw slice operands".into(),
            });
        }
        Ok(operands)
    }
}

/// Encodes a register range.
#[inline]
pub fn encode_reg_range(range: RegRange, output: &mut Vec<u8>) {
    encode_reg(range.start, output);
    output.push(range.count);
}

/// Decodes a register range.
#[inline]
pub fn decode_reg_range(data: &[u8], offset: &mut usize) -> VbcResult<RegRange> {
    let start = decode_reg(data, offset)?;
    let count = decode_u8(data, offset)?;
    Ok(RegRange { start, count })
}

// ============================================================================
// String Encoding
// ============================================================================

/// Encodes a string as length-prefixed UTF-8.
#[inline]
pub fn encode_string(s: &str, output: &mut Vec<u8>) {
    encode_varint(s.len() as u64, output);
    output.extend_from_slice(s.as_bytes());
}

/// Validate a length-prefixed payload against its enclosing byte slice.
#[inline]
pub(crate) fn decode_payload_range(
    data: &[u8],
    offset: &mut usize,
) -> VbcResult<std::ops::Range<usize>> {
    let encoded_len = decode_varint(data, offset)?;
    let start = *offset;
    let len = usize::try_from(encoded_len).map_err(|_| VbcError::eof(start, usize::MAX))?;
    if len > data.len() - start {
        return Err(VbcError::eof(start, len));
    }
    *offset = start + len;
    Ok(start..*offset)
}

/// Decodes a length-prefixed string.
#[inline]
pub fn decode_string(data: &[u8], offset: &mut usize) -> VbcResult<String> {
    let range = decode_payload_range(data, offset)?;
    let start = range.start;
    String::from_utf8(data[range].to_vec()).map_err(|error| VbcError::InvalidUtf8 {
        offset: start as u32,
        error,
    })
}

/// Decodes raw bytes with length prefix.
#[inline]
pub fn decode_bytes(data: &[u8], offset: &mut usize) -> VbcResult<Vec<u8>> {
    Ok(data[decode_payload_range(data, offset)?].to_vec())
}

// ============================================================================
// Size Calculations
// ============================================================================

/// Returns the encoded size of a VarInt.
#[inline]
pub fn varint_size(value: u64) -> usize {
    if value == 0 {
        return 1;
    }
    let bits = 64 - value.leading_zeros();
    bits.div_ceil(7) as usize
}

/// Returns the encoded size of a signed VarInt.
#[inline]
pub fn signed_varint_size(value: i64) -> usize {
    let zigzag = ((value << 1) ^ (value >> 63)) as u64;
    varint_size(zigzag)
}

/// Returns the encoded size of a register.
#[inline]
pub fn reg_size(reg: Reg) -> usize {
    if reg.0 < 128 { 1 } else { 2 }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    // ========================================================================
    // VarInt Edge Case Tests
    // ========================================================================

    #[test]
    fn test_varint_encode_decode() {
        let test_values: &[u64] = &[
            0,
            1,
            127,
            128,
            255,
            256,
            16383,
            16384,
            1_000_000,
            u64::MAX >> 1,
        ];

        for &value in test_values {
            let mut encoded = Vec::new();
            encode_varint(value, &mut encoded);

            let mut offset = 0;
            let decoded = decode_varint(&encoded, &mut offset).unwrap();
            assert_eq!(decoded, value, "Failed for value {}", value);
            assert_eq!(offset, encoded.len());
        }
    }

    #[test]
    fn test_varint_edge_cases() {
        // Test boundary values around encoding transitions
        let edge_cases: &[(u64, usize)] = &[
            (0, 1),                 // Minimum value
            (1, 1),                 // Smallest positive
            (0x7F, 1),              // Max 1-byte value (127)
            (0x80, 2),              // Min 2-byte value (128)
            (0xFF, 2),              // 255
            (0x3FFF, 2),            // Max 2-byte value (16383)
            (0x4000, 3),            // Min 3-byte value (16384)
            (0x1FFFFF, 3),          // Max 3-byte value
            (0x200000, 4),          // Min 4-byte value
            (0xFFFFFFF, 4),         // Max 4-byte value
            (0x10000000, 5),        // Min 5-byte value
            (u32::MAX as u64, 5),   // u32::MAX
            (0x7FFFFFFFF, 5),       // Max 5-byte value
            (0x800000000, 6),       // Min 6-byte value
            (0x3FFFFFFFFFF, 6),     // Max 6-byte value
            (0x40000000000, 7),     // Min 7-byte value
            (0x1FFFFFFFFFFFF, 7),   // Max 7-byte value
            (0x2000000000000, 8),   // Min 8-byte value
            (0xFFFFFFFFFFFFFF, 8),  // Max 8-byte value
            (0x100000000000000, 9), // Min 9-byte value
            (u64::MAX, 10),         // Maximum u64 value
        ];

        for &(value, expected_size) in edge_cases {
            let mut encoded = Vec::new();
            let size = encode_varint(value, &mut encoded);
            assert_eq!(
                size, expected_size,
                "Unexpected encoding size for value {:#x}: got {} bytes, expected {}",
                value, size, expected_size
            );
            assert_eq!(
                encoded.len(),
                expected_size,
                "Buffer length mismatch for {:#x}",
                value
            );

            // Verify round-trip
            let mut offset = 0;
            let decoded = decode_varint(&encoded, &mut offset).unwrap();
            assert_eq!(decoded, value, "Round-trip failed for value {:#x}", value);
            assert_eq!(offset, expected_size);
        }
    }

    #[test]
    fn test_varint_u32_max() {
        let value = u32::MAX as u64;
        let mut encoded = Vec::new();
        encode_varint(value, &mut encoded);

        let mut offset = 0;
        let decoded = decode_varint(&encoded, &mut offset).unwrap();
        assert_eq!(decoded, value);
    }

    #[test]
    fn test_varint_u64_max() {
        let value = u64::MAX;
        let mut encoded = Vec::new();
        let size = encode_varint(value, &mut encoded);
        assert_eq!(size, 10); // u64::MAX requires 10 bytes

        let mut offset = 0;
        let decoded = decode_varint(&encoded, &mut offset).unwrap();
        assert_eq!(decoded, value);
    }

    #[test]
    fn test_varint_powers_of_two() {
        for shift in 0..64u32 {
            let value = 1u64 << shift;
            let mut encoded = Vec::new();
            encode_varint(value, &mut encoded);

            let mut offset = 0;
            let decoded = decode_varint(&encoded, &mut offset).unwrap();
            assert_eq!(decoded, value, "Failed for 2^{}", shift);
        }
    }

    #[test]
    fn test_varint_powers_of_two_minus_one() {
        for shift in 1..64u32 {
            let value = (1u64 << shift) - 1;
            let mut encoded = Vec::new();
            encode_varint(value, &mut encoded);

            let mut offset = 0;
            let decoded = decode_varint(&encoded, &mut offset).unwrap();
            assert_eq!(decoded, value, "Failed for 2^{} - 1", shift);
        }
    }

    // ========================================================================
    // VarInt Writer/Reader Tests
    // ========================================================================

    #[test]
    fn test_write_varint() {
        let test_values: &[u64] = &[0, 1, 127, 128, 255, 16383, 16384, u32::MAX as u64, u64::MAX];

        for &value in test_values {
            let mut buffer = Vec::new();
            let size = write_varint(value, &mut buffer).unwrap();

            // Compare with encode_varint
            let mut expected = Vec::new();
            let expected_size = encode_varint(value, &mut expected);

            assert_eq!(size, expected_size, "Size mismatch for {}", value);
            assert_eq!(buffer, expected, "Buffer mismatch for {}", value);
        }
    }

    #[test]
    fn test_read_varint() {
        let test_values: &[u64] = &[0, 1, 127, 128, 255, 16383, 16384, u32::MAX as u64, u64::MAX];

        for &value in test_values {
            let mut encoded = Vec::new();
            encode_varint(value, &mut encoded);

            let mut cursor = Cursor::new(&encoded);
            let decoded = read_varint(&mut cursor).unwrap();
            assert_eq!(decoded, value, "Failed for value {}", value);
        }
    }

    #[test]
    fn test_read_varint_eof() {
        let incomplete = [0x80]; // Continuation bit set but no more bytes
        let mut cursor = Cursor::new(&incomplete[..]);
        let result = read_varint(&mut cursor);
        assert!(result.is_err());
    }

    #[test]
    fn test_read_varint_overflow() {
        // 10 bytes with all continuation bits set followed by more continuation
        // This would exceed 64 bits
        let overflow_data: [u8; 11] = [
            0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x00,
        ];
        let mut cursor = Cursor::new(&overflow_data[..]);
        let result = read_varint(&mut cursor);
        assert!(result.is_err());
    }

    #[test]
    fn test_decode_string_rejects_offset_overflow() {
        // Hostile encoding: a varint length near usize::MAX followed
        // by a tiny payload. Pre-fix `*offset + len` wraps usize and
        // the wrapped value passes the `> data.len()` check, opening
        // a path to read from the wrong region. Post-fix
        // `checked_add` rejects via `Eof`.
        //

        // u64::MAX encodes as [0xff×9, 0x01]. Decoded as usize this
        // is u64::MAX → adding any positive *offset overflows.
        let mut data: Vec<u8> = vec![0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01];
        // Advance offset by some amount before the decode, so that
        // *offset > 0 and overflow is reachable on the addition.
        data.push(b'X');
        let mut offset = 1;
        let r = decode_string(&data, &mut offset);
        assert!(
            r.is_err(),
            "decode_string must reject overflow-claiming length"
        );

        let mut offset = 1;
        let r = decode_bytes(&data, &mut offset);
        assert!(
            r.is_err(),
            "decode_bytes must reject overflow-claiming length"
        );
    }

    #[test]
    fn test_decode_varint_byte9_bits_1_to_6_must_be_zero() {
        // The 10-byte varint encoding of u64::MAX is:
        //  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01]
        // Byte[9] must be exactly 0x01 — only bit 0 is meaningful at
        // shift=63. Any value with bits 1..6 set claims a position
        // past u64::MAX and must be rejected, even though byte[9]'s
        // continuation bit is clear (which would otherwise terminate
        // the varint and silently drop the high bits).
        for invalid_byte9 in [0x02u8, 0x04, 0x08, 0x10, 0x20, 0x40, 0x7F] {
            let data: [u8; 10] = [
                0xFF,
                0xFF,
                0xFF,
                0xFF,
                0xFF,
                0xFF,
                0xFF,
                0xFF,
                0xFF,
                invalid_byte9,
            ];
            let mut offset = 0;
            assert!(
                decode_varint(&data, &mut offset).is_err(),
                "byte[9]=0x{:02x} must be rejected but was accepted",
                invalid_byte9,
            );
            // Same defense in the Reader-based variant.
            let mut cursor = Cursor::new(&data[..]);
            assert!(
                read_varint(&mut cursor).is_err(),
                "read_varint: byte[9]=0x{:02x} must be rejected",
                invalid_byte9,
            );
        }

        // u64::MAX encoding (byte[9] == 0x01) is the legitimate boundary
        // value and MUST be accepted.
        let valid: [u8; 10] = [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01];
        let mut offset = 0;
        let v = decode_varint(&valid, &mut offset).expect("u64::MAX encoding must decode");
        assert_eq!(v, u64::MAX);

        let mut cursor = Cursor::new(&valid[..]);
        let r = read_varint(&mut cursor).expect("u64::MAX encoding must decode (reader path)");
        assert_eq!(r, u64::MAX);
    }

    // ========================================================================
    // Signed VarInt Tests (ZigZag Encoding)
    // ========================================================================

    #[test]
    fn test_signed_varint_encode_decode() {
        let test_values: &[i64] = &[
            0,
            1,
            -1,
            127,
            -128,
            1000,
            -1000,
            i64::MAX >> 1,
            i64::MIN >> 1,
        ];

        for &value in test_values {
            let mut encoded = Vec::new();
            encode_signed_varint(value, &mut encoded);

            let mut offset = 0;
            let decoded = decode_signed_varint(&encoded, &mut offset).unwrap();
            assert_eq!(decoded, value, "Failed for value {}", value);
        }
    }

    #[test]
    fn test_signed_varint_positive_values() {
        let positive_values: &[i64] = &[
            0,
            1,
            2,
            63,
            64,
            127,
            128,
            255,
            256,
            16383,
            16384,
            i32::MAX as i64,
            i64::MAX,
        ];

        for &value in positive_values {
            let mut encoded = Vec::new();
            encode_signed_varint(value, &mut encoded);

            let mut offset = 0;
            let decoded = decode_signed_varint(&encoded, &mut offset).unwrap();
            assert_eq!(decoded, value, "Failed for positive value {}", value);
        }
    }

    #[test]
    fn test_signed_varint_negative_values() {
        let negative_values: &[i64] = &[
            -1,
            -2,
            -64,
            -65,
            -128,
            -129,
            -256,
            -16384,
            -16385,
            i32::MIN as i64,
            i64::MIN,
        ];

        for &value in negative_values {
            let mut encoded = Vec::new();
            encode_signed_varint(value, &mut encoded);

            let mut offset = 0;
            let decoded = decode_signed_varint(&encoded, &mut offset).unwrap();
            assert_eq!(decoded, value, "Failed for negative value {}", value);
        }
    }

    #[test]
    fn test_signed_varint_zigzag_mapping() {
        // Verify ZigZag mapping: 0 -> 0, -1 -> 1, 1 -> 2, -2 -> 3, 2 -> 4, ...
        let pairs: &[(i64, u64)] = &[
            (0, 0),
            (-1, 1),
            (1, 2),
            (-2, 3),
            (2, 4),
            (-3, 5),
            (3, 6),
            (i64::MAX, u64::MAX - 1),
            (i64::MIN, u64::MAX),
        ];

        for &(signed, expected_zigzag) in pairs {
            let zigzag = ((signed << 1) ^ (signed >> 63)) as u64;
            assert_eq!(
                zigzag, expected_zigzag,
                "ZigZag mapping wrong for {}",
                signed
            );
        }
    }

    #[test]
    fn test_signed_varint_extremes() {
        // i64::MAX and i64::MIN
        for &value in &[i64::MAX, i64::MIN] {
            let mut encoded = Vec::new();
            encode_signed_varint(value, &mut encoded);

            let mut offset = 0;
            let decoded = decode_signed_varint(&encoded, &mut offset).unwrap();
            assert_eq!(decoded, value);
        }
    }

    // ========================================================================
    // VarInt Size Calculation Tests
    // ========================================================================

    #[test]
    fn test_varint_size() {
        assert_eq!(varint_size(0), 1);
        assert_eq!(varint_size(127), 1);
        assert_eq!(varint_size(128), 2);
        assert_eq!(varint_size(16383), 2);
        assert_eq!(varint_size(16384), 3);
    }

    #[test]
    fn test_varint_size_comprehensive() {
        let test_cases: &[(u64, usize)] = &[
            (0, 1),
            (1, 1),
            (0x7F, 1),
            (0x80, 2),
            (0x3FFF, 2),
            (0x4000, 3),
            (0x1FFFFF, 3),
            (0x200000, 4),
            (u32::MAX as u64, 5),
            (u64::MAX, 10),
        ];

        for &(value, expected_size) in test_cases {
            let calculated = varint_size(value);
            assert_eq!(
                calculated, expected_size,
                "varint_size({:#x}) = {}, expected {}",
                value, calculated, expected_size
            );

            // Also verify against actual encoding
            let mut encoded = Vec::new();
            encode_varint(value, &mut encoded);
            assert_eq!(
                encoded.len(),
                expected_size,
                "Actual encoding size for {:#x} differs from varint_size",
                value
            );
        }
    }

    #[test]
    fn test_signed_varint_size() {
        // Test size calculation for signed values
        let test_cases: &[(i64, usize)] = &[
            (0, 1),
            (-1, 1),
            (1, 1),
            (63, 1),
            (-64, 1),
            (64, 2),
            (-65, 2),
            (8191, 2),
            (-8192, 2),
        ];

        for &(value, expected_size) in test_cases {
            let calculated = signed_varint_size(value);
            assert_eq!(
                calculated, expected_size,
                "signed_varint_size({}) = {}, expected {}",
                value, calculated, expected_size
            );

            // Verify against actual encoding
            let mut encoded = Vec::new();
            encode_signed_varint(value, &mut encoded);
            assert_eq!(encoded.len(), expected_size);
        }
    }

    // ========================================================================
    // Fixed-Width Encoding Tests
    // ========================================================================

    #[test]
    fn test_fixed_width() {
        let mut buf = Vec::new();

        encode_u16(0x1234, &mut buf);
        encode_u32(0x12345678, &mut buf);
        encode_u64(0x123456789ABCDEF0, &mut buf);
        encode_f64(3.14159, &mut buf);

        let mut offset = 0;
        assert_eq!(decode_u16(&buf, &mut offset).unwrap(), 0x1234);
        assert_eq!(decode_u32(&buf, &mut offset).unwrap(), 0x12345678);
        assert_eq!(decode_u64(&buf, &mut offset).unwrap(), 0x123456789ABCDEF0);
        assert!((decode_f64(&buf, &mut offset).unwrap() - 3.14159).abs() < 1e-10);
    }

    #[test]
    fn test_decode_u8() {
        let data = [0x00, 0x01, 0x7F, 0x80, 0xFF];
        for (i, &expected) in data.iter().enumerate() {
            let mut offset = i;
            let decoded = decode_u8(&data, &mut offset).unwrap();
            assert_eq!(decoded, expected);
            assert_eq!(offset, i + 1);
        }
    }

    #[test]
    fn test_decode_u8_edge_cases() {
        // Test all possible u8 values
        for value in 0u8..=255 {
            let data = [value];
            let mut offset = 0;
            let decoded = decode_u8(&data, &mut offset).unwrap();
            assert_eq!(decoded, value);
        }
    }

    #[test]
    fn test_u16_encode_decode() {
        let test_values: &[u16] = &[0, 1, 0x00FF, 0x0100, 0x7FFF, 0x8000, 0xFFFF];

        for &value in test_values {
            let mut buf = Vec::new();
            encode_u16(value, &mut buf);
            assert_eq!(buf.len(), 2);

            // Verify little-endian encoding
            assert_eq!(buf[0], (value & 0xFF) as u8);
            assert_eq!(buf[1], (value >> 8) as u8);

            let mut offset = 0;
            let decoded = decode_u16(&buf, &mut offset).unwrap();
            assert_eq!(decoded, value);
            assert_eq!(offset, 2);
        }
    }

    #[test]
    fn test_u32_encode_decode() {
        let test_values: &[u32] = &[
            0, 1, 0xFF, 0x100, 0xFFFF, 0x10000, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
        ];

        for &value in test_values {
            let mut buf = Vec::new();
            encode_u32(value, &mut buf);
            assert_eq!(buf.len(), 4);

            let mut offset = 0;
            let decoded = decode_u32(&buf, &mut offset).unwrap();
            assert_eq!(decoded, value);
            assert_eq!(offset, 4);
        }
    }

    #[test]
    fn test_u64_encode_decode() {
        let test_values: &[u64] = &[
            0,
            1,
            0xFF,
            0xFFFF,
            0xFFFFFFFF,
            0x7FFFFFFFFFFFFFFF,
            0x8000000000000000,
            0xFFFFFFFFFFFFFFFF,
        ];

        for &value in test_values {
            let mut buf = Vec::new();
            encode_u64(value, &mut buf);
            assert_eq!(buf.len(), 8);

            let mut offset = 0;
            let decoded = decode_u64(&buf, &mut offset).unwrap();
            assert_eq!(decoded, value);
            assert_eq!(offset, 8);
        }
    }

    #[test]
    fn test_i64_encode_decode() {
        let test_values: &[i64] = &[
            0,
            1,
            -1,
            127,
            -128,
            i32::MAX as i64,
            i32::MIN as i64,
            i64::MAX,
            i64::MIN,
        ];

        for &value in test_values {
            let mut buf = Vec::new();
            encode_i64(value, &mut buf);
            assert_eq!(buf.len(), 8);

            let mut offset = 0;
            let decoded = decode_i64(&buf, &mut offset).unwrap();
            assert_eq!(decoded, value);
            assert_eq!(offset, 8);
        }
    }

    #[test]
    fn test_f64_encode_decode() {
        let test_values: &[f64] = &[
            0.0,
            -0.0,
            1.0,
            -1.0,
            std::f64::consts::PI,
            std::f64::consts::E,
            f64::MIN,
            f64::MAX,
            f64::MIN_POSITIVE,
            f64::EPSILON,
        ];

        for &value in test_values {
            let mut buf = Vec::new();
            encode_f64(value, &mut buf);
            assert_eq!(buf.len(), 8);

            let mut offset = 0;
            let decoded = decode_f64(&buf, &mut offset).unwrap();
            assert_eq!(decoded, value);
        }
    }

    #[test]
    fn test_f64_special_values() {
        // Test special floating point values
        let special_values: &[f64] = &[f64::INFINITY, f64::NEG_INFINITY];

        for &value in special_values {
            let mut buf = Vec::new();
            encode_f64(value, &mut buf);

            let mut offset = 0;
            let decoded = decode_f64(&buf, &mut offset).unwrap();
            assert_eq!(decoded, value);
        }

        // NaN requires special handling since NaN != NaN
        let mut buf = Vec::new();
        encode_f64(f64::NAN, &mut buf);
        let mut offset = 0;
        let decoded = decode_f64(&buf, &mut offset).unwrap();
        assert!(decoded.is_nan());
    }

    // ========================================================================
    // Error Handling Tests
    // ========================================================================

    #[test]
    fn test_eof_errors() {
        let short_data = [0x80]; // Incomplete VarInt
        let mut offset = 0;
        assert!(decode_varint(&short_data, &mut offset).is_err());

        let empty_data: &[u8] = &[];
        let mut offset = 0;
        assert!(decode_u32(empty_data, &mut offset).is_err());
    }

    #[test]
    fn test_decode_from_empty_buffer() {
        let empty: &[u8] = &[];

        // VarInt from empty
        let mut offset = 0;
        let result = decode_varint(empty, &mut offset);
        assert!(result.is_err());

        // u8 from empty
        let mut offset = 0;
        let result = decode_u8(empty, &mut offset);
        assert!(result.is_err());

        // u16 from empty
        let mut offset = 0;
        let result = decode_u16(empty, &mut offset);
        assert!(result.is_err());

        // u32 from empty
        let mut offset = 0;
        let result = decode_u32(empty, &mut offset);
        assert!(result.is_err());

        // u64 from empty
        let mut offset = 0;
        let result = decode_u64(empty, &mut offset);
        assert!(result.is_err());

        // i64 from empty
        let mut offset = 0;
        let result = decode_i64(empty, &mut offset);
        assert!(result.is_err());

        // f64 from empty
        let mut offset = 0;
        let result = decode_f64(empty, &mut offset);
        assert!(result.is_err());

        // String from empty
        let mut offset = 0;
        let result = decode_string(empty, &mut offset);
        assert!(result.is_err());

        // Register from empty
        let mut offset = 0;
        let result = decode_reg(empty, &mut offset);
        assert!(result.is_err());
    }

    #[test]
    fn test_decode_buffer_too_short() {
        // u16 needs 2 bytes
        let one_byte: &[u8] = &[0x12];
        let mut offset = 0;
        assert!(decode_u16(one_byte, &mut offset).is_err());

        // u32 needs 4 bytes
        let three_bytes: &[u8] = &[0x12, 0x34, 0x56];
        let mut offset = 0;
        assert!(decode_u32(three_bytes, &mut offset).is_err());

        // u64 needs 8 bytes
        let seven_bytes: &[u8] = &[0x12, 0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE];
        let mut offset = 0;
        assert!(decode_u64(seven_bytes, &mut offset).is_err());

        // i64 needs 8 bytes
        let mut offset = 0;
        assert!(decode_i64(seven_bytes, &mut offset).is_err());

        // f64 needs 8 bytes
        let mut offset = 0;
        assert!(decode_f64(seven_bytes, &mut offset).is_err());
    }

    #[test]
    fn test_varint_overflow_error() {
        // Create a VarInt that would overflow 64 bits
        // After 9 bytes with continuation bits, we have 63 bits; 10th byte can only have 1 bit
        // 11 bytes with continuation bits would be invalid
        let overflow_data: [u8; 10] = [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x80];
        let mut offset = 0;
        let result = decode_varint(&overflow_data, &mut offset);
        assert!(result.is_err());

        // Verify the error type
        if let Err(VbcError::VarIntOverflow { .. }) = result {
            // Expected
        } else {
            panic!("Expected VarIntOverflow error");
        }
    }

    #[test]
    fn test_incomplete_varint() {
        // Various incomplete VarInts (continuation bit set at end)
        let incomplete_cases: &[&[u8]] = &[
            &[0x80],                         // 1 byte, needs more
            &[0x80, 0x80],                   // 2 bytes, needs more
            &[0xFF, 0xFF, 0xFF],             // 3 bytes, needs more
            &[0xFF, 0xFF, 0xFF, 0xFF, 0xFF], // 5 bytes, needs more
        ];

        for &data in incomplete_cases {
            let mut offset = 0;
            let result = decode_varint(data, &mut offset);
            assert!(result.is_err(), "Expected error for incomplete VarInt");
        }
    }

    // ========================================================================
    // Register Encoding Tests
    // ========================================================================

    #[test]
    fn test_reg_encode_decode() {
        for idx in [0, 1, 127, 128, 255, 1000, Reg::MAX] {
            let reg = Reg(idx);
            let mut buf = Vec::new();
            encode_reg(reg, &mut buf);

            let mut offset = 0;
            let decoded = decode_reg(&buf, &mut offset).unwrap();
            assert_eq!(decoded, reg);
        }
    }

    #[test]
    fn test_reg_single_byte_encoding() {
        // Registers 0-127 should encode in 1 byte
        for idx in 0..128u16 {
            let reg = Reg(idx);
            let mut buf = Vec::new();
            encode_reg(reg, &mut buf);

            assert_eq!(buf.len(), 1, "Register {} should encode in 1 byte", idx);
            assert_eq!(buf[0], idx as u8);
            assert!(buf[0] & 0x80 == 0, "High bit should not be set");

            let mut offset = 0;
            let decoded = decode_reg(&buf, &mut offset).unwrap();
            assert_eq!(decoded, reg);
            assert_eq!(offset, 1);
        }
    }

    #[test]
    fn test_reg_two_byte_encoding() {
        // Registers 128-16383 should encode in 2 bytes
        let two_byte_regs: &[u16] = &[128, 129, 255, 256, 1000, 8191, 8192, 16382, 16383];

        for &idx in two_byte_regs {
            let reg = Reg(idx);
            let mut buf = Vec::new();
            encode_reg(reg, &mut buf);

            assert_eq!(buf.len(), 2, "Register {} should encode in 2 bytes", idx);
            assert!(
                buf[0] & 0x80 != 0,
                "High bit should be set for 2-byte encoding"
            );

            let mut offset = 0;
            let decoded = decode_reg(&buf, &mut offset).unwrap();
            assert_eq!(decoded, reg);
            assert_eq!(offset, 2);
        }
    }

    #[test]
    fn test_reg_all_single_byte_values() {
        for idx in 0..128u16 {
            let reg = Reg(idx);
            let mut buf = Vec::new();
            encode_reg(reg, &mut buf);

            let mut offset = 0;
            let decoded = decode_reg(&buf, &mut offset).unwrap();
            assert_eq!(decoded.0, idx);
        }
    }

    #[test]
    fn test_reg_max_value() {
        let reg = Reg(Reg::MAX);
        let mut buf = Vec::new();
        encode_reg(reg, &mut buf);

        let mut offset = 0;
        let decoded = decode_reg(&buf, &mut offset).unwrap();
        assert_eq!(decoded, reg);
        assert_eq!(decoded.0, Reg::MAX);
    }

    #[test]
    fn test_reg_size() {
        assert_eq!(reg_size(Reg(0)), 1);
        assert_eq!(reg_size(Reg(127)), 1);
        assert_eq!(reg_size(Reg(128)), 2);
        assert_eq!(reg_size(Reg(Reg::MAX)), 2);
    }

    // ========================================================================
    // Register Range Tests
    // ========================================================================

    #[test]
    fn test_reg_range() {
        let range = RegRange::new(Reg(5), 10);
        let mut buf = Vec::new();
        encode_reg_range(range, &mut buf);

        let mut offset = 0;
        let decoded = decode_reg_range(&buf, &mut offset).unwrap();
        assert_eq!(decoded.start, Reg(5));
        assert_eq!(decoded.count, 10);
    }

    #[test]
    fn test_reg_range_single_byte_start() {
        let range = RegRange::new(Reg(50), 5);
        let mut buf = Vec::new();
        encode_reg_range(range, &mut buf);

        // 1 byte for reg + 1 byte for count = 2 bytes
        assert_eq!(buf.len(), 2);

        let mut offset = 0;
        let decoded = decode_reg_range(&buf, &mut offset).unwrap();
        assert_eq!(decoded.start, Reg(50));
        assert_eq!(decoded.count, 5);
    }

    #[test]
    fn test_reg_range_two_byte_start() {
        let range = RegRange::new(Reg(200), 8);
        let mut buf = Vec::new();
        encode_reg_range(range, &mut buf);

        // 2 bytes for reg + 1 byte for count = 3 bytes
        assert_eq!(buf.len(), 3);

        let mut offset = 0;
        let decoded = decode_reg_range(&buf, &mut offset).unwrap();
        assert_eq!(decoded.start, Reg(200));
        assert_eq!(decoded.count, 8);
    }

    #[test]
    fn test_reg_range_edge_cases() {
        let test_cases: &[(Reg, u8)] = &[
            (Reg(0), 0),
            (Reg(0), 1),
            (Reg(0), 255),
            (Reg(127), 128),
            (Reg(128), 64),
            (Reg(Reg::MAX), 255),
        ];

        for &(start, count) in test_cases {
            let range = RegRange::new(start, count);
            let mut buf = Vec::new();
            encode_reg_range(range, &mut buf);

            let mut offset = 0;
            let decoded = decode_reg_range(&buf, &mut offset).unwrap();
            assert_eq!(decoded.start, start);
            assert_eq!(decoded.count, count);
        }
    }

    // ========================================================================
    // String Encoding Tests
    // ========================================================================

    #[test]
    fn test_string_encode_decode() {
        let test_strings = ["", "hello", "hello world", "🦀 Rust"];

        for s in test_strings {
            let mut buf = Vec::new();
            encode_string(s, &mut buf);

            let mut offset = 0;
            let decoded = decode_string(&buf, &mut offset).unwrap();
            assert_eq!(decoded, s);
        }
    }

    #[test]
    fn test_string_empty() {
        let mut buf = Vec::new();
        encode_string("", &mut buf);

        // Empty string should encode as single byte (length 0)
        assert_eq!(buf.len(), 1);
        assert_eq!(buf[0], 0);

        let mut offset = 0;
        let decoded = decode_string(&buf, &mut offset).unwrap();
        assert_eq!(decoded, "");
    }

    #[test]
    fn test_string_unicode() {
        let unicode_strings = [
            "Hello, 世界!",
            "Привет мир",
            "🎉🎊🎁",
            "日本語テスト",
            "α β γ δ ε",
        ];

        for s in unicode_strings {
            let mut buf = Vec::new();
            encode_string(s, &mut buf);

            let mut offset = 0;
            let decoded = decode_string(&buf, &mut offset).unwrap();
            assert_eq!(decoded, s);
        }
    }

    #[test]
    fn test_string_long() {
        // Test string longer than 127 bytes (requires 2-byte length)
        let long_string: String = "a".repeat(200);
        let mut buf = Vec::new();
        encode_string(&long_string, &mut buf);

        let mut offset = 0;
        let decoded = decode_string(&buf, &mut offset).unwrap();
        assert_eq!(decoded, long_string);
    }

    // ========================================================================
    // Bytes Encoding Tests
    // ========================================================================

    #[test]
    fn test_bytes_decode() {
        let test_cases: &[&[u8]] = &[&[], &[0x00], &[0xFF], &[0x01, 0x02, 0x03, 0x04, 0x05]];

        for &data in test_cases {
            let mut buf = Vec::new();
            encode_varint(data.len() as u64, &mut buf);
            buf.extend_from_slice(data);

            let mut offset = 0;
            let decoded = decode_bytes(&buf, &mut offset).unwrap();
            assert_eq!(decoded, data);
        }
    }

    // ========================================================================
    // Round-Trip Tests
    // ========================================================================

    #[test]
    fn test_varint_roundtrip_all_sizes() {
        // Test one value for each encoding size (1-10 bytes)
        let values: &[u64] = &[
            0,                 // 1 byte
            200,               // 2 bytes
            20000,             // 3 bytes
            2000000,           // 4 bytes
            200000000,         // 5 bytes
            20000000000,       // 6 bytes
            2000000000000,     // 7 bytes
            200000000000000,   // 8 bytes
            20000000000000000, // 9 bytes
            u64::MAX,          // 10 bytes
        ];

        for &value in values {
            let mut encoded = Vec::new();
            encode_varint(value, &mut encoded);

            let mut offset = 0;
            let decoded = decode_varint(&encoded, &mut offset).unwrap();
            assert_eq!(decoded, value);
            assert_eq!(offset, encoded.len());
        }
    }

    #[test]
    fn test_mixed_data_roundtrip() {
        // Encode multiple values of different types
        let mut buf = Vec::new();

        encode_varint(42, &mut buf);
        encode_u16(0x1234, &mut buf);
        encode_signed_varint(-100, &mut buf);
        encode_u32(0xDEADBEEF, &mut buf);
        encode_reg(Reg(255), &mut buf);
        encode_u64(0x123456789ABCDEF0, &mut buf);
        encode_string("test", &mut buf);
        encode_i64(-999999, &mut buf);
        encode_f64(2.71828, &mut buf);

        // Decode in same order
        let mut offset = 0;
        assert_eq!(decode_varint(&buf, &mut offset).unwrap(), 42);
        assert_eq!(decode_u16(&buf, &mut offset).unwrap(), 0x1234);
        assert_eq!(decode_signed_varint(&buf, &mut offset).unwrap(), -100);
        assert_eq!(decode_u32(&buf, &mut offset).unwrap(), 0xDEADBEEF);
        assert_eq!(decode_reg(&buf, &mut offset).unwrap(), Reg(255));
        assert_eq!(decode_u64(&buf, &mut offset).unwrap(), 0x123456789ABCDEF0);
        assert_eq!(decode_string(&buf, &mut offset).unwrap(), "test");
        assert_eq!(decode_i64(&buf, &mut offset).unwrap(), -999999);
        assert!((decode_f64(&buf, &mut offset).unwrap() - 2.71828).abs() < 1e-10);

        // Should have consumed entire buffer
        assert_eq!(offset, buf.len());
    }

    #[test]
    fn test_sequential_decoding_with_offset() {
        let mut buf = Vec::new();

        // Encode 5 varints
        for i in 0..5u64 {
            encode_varint(i * 100, &mut buf);
        }

        // Decode them sequentially, verifying offset advances correctly
        let mut offset = 0;
        for i in 0..5u64 {
            let value = decode_varint(&buf, &mut offset).unwrap();
            assert_eq!(value, i * 100);
        }
        assert_eq!(offset, buf.len());
    }

    #[test]
    fn test_offset_at_end_of_buffer() {
        let buf = vec![0x42]; // Single byte: varint 66

        // Decode once - should succeed
        let mut offset = 0;
        let value = decode_varint(&buf, &mut offset).unwrap();
        assert_eq!(value, 0x42);
        assert_eq!(offset, 1);

        // Try to decode again - should fail (offset at end)
        let result = decode_varint(&buf, &mut offset);
        assert!(result.is_err());
    }
}
