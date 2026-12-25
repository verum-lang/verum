//! Physical ABI facts for declarations and foreign records. These values belong
//! to a configured machine and are never serialized into the VBC type table.

use crate::module::CType;
use verum_common::Maybe;

/// A scalar's byte extent and ABI alignment, both in bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScalarLayout {
    size: u16,
    alignment: u16,
}

impl ScalarLayout {
    /// Scalar size in bytes, excluding any additional array padding.
    pub fn size(self) -> u16 {
        self.size
    }

    /// Required byte alignment.
    pub fn alignment(self) -> u16 {
        self.alignment
    }

    fn pair(self) -> (u16, u16) {
        (self.size, self.alignment)
    }

    pub(crate) fn extent(self) -> (u64, u64) {
        (u64::from(self.size), u64::from(self.alignment))
    }
}

/// Facts shared by source constants, VM reflection and LLVM lowering.
/// A program pointer uses the program address space. It need not have the
/// representation of an address-space-zero data pointer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetLayout {
    data: ScalarLayout,
    program: ScalarLayout,
    integers: [u16; 5],
    floats: [u16; 2],
    aggregate: u16,
}

impl TargetLayout {
    /// Portable virtual-machine declaration ABI for execution without a
    /// selected native backend. It also describes the historical archive
    /// format. Machine reflection must use the actual target's DataLayout.
    pub const VBC: Self = Self {
        data: ScalarLayout {
            size: verum_common::layout::POINTER_SIZE as u16,
            alignment: verum_common::layout::POINTER_SIZE as u16,
        },
        program: ScalarLayout {
            size: verum_common::layout::POINTER_SIZE as u16,
            alignment: verum_common::layout::POINTER_SIZE as u16,
        },
        integers: [1, 2, 4, 8, 16],
        floats: [4, 8],
        aggregate: 1,
    };

    /// Construct from the LLVM store size and required ABI alignment of
    /// pointers, the ABI alignments of i8 through i128, f32 and f64, and
    /// the alignment of an empty non-packed struct. Never accept truncation.
    pub fn new(
        data: (u64, u32),
        program: (u64, u32),
        integers: [u32; 5],
        floats: [u32; 2],
        aggregate: u32,
    ) -> Result<Self, &'static str> {
        fn alignment(bytes: u32) -> Result<u16, &'static str> {
            if !bytes.is_power_of_two() {
                return Err("target ABI alignment is not a positive power of two");
            }
            u16::try_from(bytes).map_err(|_| "target ABI alignment exceeds layout limits")
        }
        fn pointer((size, align): (u64, u32)) -> Result<ScalarLayout, &'static str> {
            if !matches!(size, 2 | 4 | 8) {
                return Err("unsupported target pointer width");
            }
            Ok(ScalarLayout {
                size: size as u16,
                alignment: alignment(align)?,
            })
        }
        let [i8, i16, i32, i64, i128] = integers;
        let [f32, f64] = floats;
        Ok(Self {
            data: pointer(data)?,
            program: pointer(program)?,
            integers: [
                alignment(i8)?,
                alignment(i16)?,
                alignment(i32)?,
                alignment(i64)?,
                alignment(i128)?,
            ],
            floats: [alignment(f32)?, alignment(f64)?],
            aggregate: alignment(aggregate)?,
        })
    }

    /// All layout inputs in a fixed order for target-specific artifact keys.
    /// Never use an in-memory Rust struct representation for a cache key.
    pub fn cache_key(self) -> [u16; 12] {
        let [i8, i16, i32, i64, i128] = self.integers;
        let [f32, f64] = self.floats;
        [
            self.data.size,
            self.data.alignment,
            self.program.size,
            self.program.alignment,
            i8,
            i16,
            i32,
            i64,
            i128,
            f32,
            f64,
            self.aggregate,
        ]
    }

    /// Address-space-zero pointer layout.
    pub fn data_pointer(self) -> ScalarLayout {
        self.data
    }

    /// Function pointer layout.
    pub fn program_pointer(self) -> ScalarLayout {
        self.program
    }

    /// Width in bits of a data pointer.
    pub fn pointer_bits(self) -> u32 {
        u32::from(self.data.size) * 8
    }

    /// Minimum alignment of an unpacked record.
    pub fn aggregate_alignment(self) -> u16 {
        self.aggregate
    }

    pub(crate) fn scalar_alignment(self, size: u64, float: bool) -> Maybe<u64> {
        let bytes = if float {
            match size {
                4 => self.floats[0],
                8 => self.floats[1],
                _ => return None,
            }
        } else {
            if !size.is_power_of_two() {
                return None;
            }
            *self.integers.get(size.trailing_zeros() as usize)?
        };
        Some(u64::from(bytes))
    }

    /// Native scalar field layout. The VM's host FFI marshaller is a separate
    /// consumer and must reject records that cannot be passed on its host.
    pub fn foreign_scalar(self, ty: CType) -> Maybe<(u16, u16)> {
        use CType::*;
        Some(match ty {
            Bool | I8 | U8 => (1, self.integers[0]),
            I16 | U16 => (2, self.integers[1]),
            I32 | U32 => (4, self.integers[2]),
            I64 | U64 => (8, self.integers[3]),
            F32 => (4, self.floats[0]),
            F64 => (8, self.floats[1]),
            Ptr | CStr | StructPtr | ArrayPtr => self.data.pair(),
            Size | Ssize => (
                self.data.size,
                self.integers[self.data.size.trailing_zeros() as usize],
            ),
            FnPtr => self.program.pair(),
            Void | StructValue => return None,
        })
    }
}
