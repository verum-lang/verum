//! One checked operand format for atomic read-modify-write instructions.
//! Comparison is selected by the operation. Declaration signedness controls
//! only the representation of the stored value and the observed result.
use crate::encoding::{decode_reg, decode_u8};
use crate::error::{VbcError, VbcResult};
use crate::instruction::{AtomicRmwOp, Reg};
use crate::type_layout::{NumericRepresentation, numeric_representation_with};
use crate::types::{TypeId, TypeRef};

/// The low nibble remains a byte width. VBC 2.137 distinguishes a signed
/// narrow VM payload and a Bool exchange from untyped integer storage.
const SIGNED: u8 = 0x80;
const BOOLEAN: u8 = 0x40;

/// Checked storage width and scalar encoding for one atomic update.
/// The operation selects the comparison independently of the stored signedness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cell(u8);

impl Cell {
    /// This list bounds generic dispatch. Supporting a new representation
    /// requires both scalar layout metadata and a checked wire encoding.
    pub(crate) const SCALARS: [TypeId; 9] = [
        TypeId::I8,
        TypeId::U8,
        TypeId::I16,
        TypeId::U16,
        TypeId::I32,
        TypeId::U32,
        TypeId::I64,
        TypeId::U64,
        TypeId::BOOL,
    ];

    /// Select a cell for an 8-, 16-, 32- or 64-bit integer, or for a boolean
    /// exchange. Other scalar and operation combinations return `None`.
    pub fn for_scalar(op: AtomicRmwOp, id: TypeId) -> Option<Self> {
        if !Self::SCALARS.contains(&id) {
            return None;
        }
        if id == TypeId::BOOL {
            return (op == AtomicRmwOp::Xchg).then_some(Self(BOOLEAN | 1));
        }
        let NumericRepresentation::Integer { bits, signed } =
            numeric_representation_with(&TypeRef::Concrete(id), |_| None)?
        else {
            return None;
        };
        if !matches!(bits, 8 | 16 | 32 | 64) {
            return None;
        }
        let width = (bits / 8) as u8;
        Some(Self(if signed && width < 8 {
            SIGNED | width
        } else {
            width
        }))
    }

    /// Return the byte encoding both the width and the representation flags.
    pub fn wire(self) -> u8 {
        self.0
    }
    /// Return the size of the addressed cell in bytes.
    pub fn width(self) -> u8 {
        self.0 & 0x0f
    }
    /// Whether a sub-word signed result needs sign extension in a managed slot.
    pub fn signed_narrow(self) -> bool {
        self.0 & SIGNED != 0
    }
    /// Whether this is a one-byte `Bool` exchange.
    pub fn boolean(self) -> bool {
        self.0 & BOOLEAN != 0
    }

    /// Mask a raw old value to its declared width. Signed observations
    /// receive an explicit SextI in the instruction stream on both tiers.
    pub(crate) fn bits(self, value: i64) -> i64 {
        (value as u64 & (u64::MAX >> (64 - self.width() * 8))) as i64
    }

    fn extend(self, value: i64, signed: bool) -> i64 {
        if !signed {
            return self.bits(value);
        }
        let shift = 64 - self.width() * 8;
        (value << shift) >> shift
    }

    /// Managed slots contain a complete tagged value. Compare the operands
    /// at the requested width, then restore the declared scalar carrier.
    pub(crate) fn update(self, op: AtomicRmwOp, current: i64, operand: i64) -> i64 {
        let signed = matches!(op, AtomicRmwOp::Max | AtomicRmwOp::Min);
        let next = op.apply(self.extend(current, signed), self.extend(operand, signed));
        self.extend(next, self.signed_narrow())
    }
}

/// Decoded only inside a length-delimited SyncExtended operand envelope.
#[derive(Clone, Copy, Debug)]
pub struct Operands {
    /// Register that receives the value observed before the update.
    pub dst: Reg,
    /// Register identifying the cell to update.
    pub ptr: Reg,
    /// Register holding the input to combine with the observed value.
    pub value: Reg,
    /// Operation that computes the replacement value.
    pub op: AtomicRmwOp,
    /// Storage representation validated for this operation.
    pub cell: Cell,
}

/// Decode exactly one atomic operand payload for the supplied VBC minor version.
/// Reject noncanonical registers, unsupported operations or cell encodings,
/// and any truncated or trailing bytes.
pub fn decode(bytes: &[u8], minor: u16) -> VbcResult<Operands> {
    let invalid = |offset, reason: &'static str| VbcError::InvalidInstructionEncoding {
        offset,
        reason: reason.into(),
    };
    let mut cursor = 0;
    let mut reg = || {
        let start = cursor;
        let r = decode_reg(bytes, &mut cursor)?;
        if r.0 > Reg::MAX || (cursor - start == 2 && r.is_short()) {
            return Err(invalid(start, "invalid atomic RMW register"));
        }
        Ok(r)
    };
    let (dst, ptr, value) = (reg()?, reg()?, reg()?);
    let opcode = decode_u8(bytes, &mut cursor)?;
    let op = AtomicRmwOp::from_byte(opcode)
        .ok_or_else(|| invalid(cursor - 1, "invalid atomic RMW operation"))?;
    let format = decode_u8(bytes, &mut cursor)?;
    let cell = Cell(format);
    if cursor != bytes.len()
        || !matches!(cell.width(), 1 | 2 | 4 | 8)
        || !(format == cell.width()
            || format == SIGNED | cell.width() && cell.width() < 8
            || format == BOOLEAN | 1 && op == AtomicRmwOp::Xchg)
    {
        return Err(invalid(
            cursor - 1,
            "invalid atomic RMW cell or operand length",
        ));
    }
    if minor < crate::format::DECLARED_ATOMIC_RMW_VERSION
        && (opcode > AtomicRmwOp::Xchg.to_byte() || format != cell.width())
    {
        return Err(invalid(
            cursor - 2,
            "atomic RMW operation or cell requires VBC 2.137",
        ));
    }
    Ok(Operands {
        dst,
        ptr,
        value,
        op,
        cell,
    })
}
