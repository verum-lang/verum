#[test]
fn region_start_matches_independent_routes_for_every_opcode_byte() {
    use super::{REGION_START, START_OSR, START_READERS, START_SCALAR};
    use crate::instruction::Opcode;

    // The former SCALAR_START table, independent of the combined mask.
    let scalar_starts = [
        Opcode::Len,
        Opcode::Mov,
        Opcode::Jmp,
        Opcode::GetF,
        Opcode::LoadI,
        Opcode::MulI,
        Opcode::AddI,
        Opcode::SubI,
        Opcode::Extended,
        Opcode::AddF,
        Opcode::SubF,
        Opcode::MulF,
        Opcode::DivF,
        Opcode::NegF,
        Opcode::AbsF,
    ]
    .map(|op| op as u8);
    let all = START_SCALAR | START_OSR | START_READERS;
    assert_eq!(all.count_ones(), 3);
    for byte in 0..=u8::MAX {
        let scalar = scalar_starts.contains(&byte);
        let comparison = (Opcode::EqI as u8..=Opcode::GeF as u8).contains(&byte)
            || (Opcode::JmpEq as u8..=Opcode::JmpGe as u8).contains(&byte);
        let len = byte == Opcode::Len as u8;
        let osr = comparison || len;
        let readers = byte == Opcode::Ref as u8;
        let candidates = REGION_START[usize::from(byte)];
        let routes = |mask: u8| {
            let active = candidates & mask;
            (
                active & START_SCALAR != 0,
                active & START_OSR != 0,
                active & START_READERS != 0,
            )
        };
        assert_eq!(candidates & !all, 0, "unknown bit at {byte:#04x}");
        assert_eq!(routes(all), (scalar, osr, readers), "full at {byte:#04x}");
        assert_eq!(
            routes(all & !START_READERS),
            (scalar, osr, false),
            "readers excluded at {byte:#04x}"
        );
        assert_eq!(
            routes(START_SCALAR),
            (scalar, false, false),
            "JIT disabled at {byte:#04x}"
        );
        // Portable loops use the unmasked comparison set even without JIT.
        assert_eq!(
            candidates & START_OSR != 0 && !len,
            comparison,
            "portable at {byte:#04x}"
        );
    }
}
