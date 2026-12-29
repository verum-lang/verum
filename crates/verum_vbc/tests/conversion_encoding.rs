//! The arithmetic envelope owns the register boundary. Width bytes cannot
//! stand in for a truncated register or extend an otherwise complete operand.
use verum_vbc::{
    Reg,
    encoding::{decode_conversion_registers, decode_integer_extension, encode_reg},
};

#[test]
fn conversion_reader_preserves_the_suffix_at_each_register_boundary() {
    let registers = [Reg(0), Reg(127), Reg(128), Reg(256), Reg(Reg::MAX)];
    for dst in registers {
        for src in registers {
            let mut wire = Default::default();
            encode_reg(dst, &mut wire);
            encode_reg(src, &mut wire);
            let width_start = wire.len();
            wire.extend_from_slice(&[8, 64]);
            for end in 0..wire.len() {
                assert!(decode_integer_extension(&wire[..end]).is_err());
                assert_eq!(decode_conversion_registers(&wire[..end]).is_ok(), end >= width_start);
            }
            assert_eq!(decode_integer_extension(&wire).unwrap(), (dst, src, 8, 64));
            wire.push(0);
            assert!(decode_integer_extension(&wire).is_err());
            assert_eq!(decode_conversion_registers(&wire).unwrap(), (dst, src, &[8, 64, 0][..]));
        }
    }
}

#[test]
fn noncanonical_and_out_of_range_slots_are_invalid_in_either_position() {
    for invalid in [[0x80, 0], [0x80, 127], [0xc0, 0], [0xff, 0xff]] {
        for pair in [[0, invalid[0], invalid[1]], [invalid[0], invalid[1], 0]] {
            let [a, b, c] = pair;
            let wire = [a, b, c, 8, 64];
            assert!(decode_conversion_registers(&wire).is_err());
            assert!(decode_integer_extension(&wire).is_err());
        }
    }
}

#[test]
fn integer_extension_accepts_only_ordered_machine_widths() {
    let widths = [8, 16, 32, 64];
    for from in u8::MIN..=u8::MAX {
        for to in u8::MIN..=u8::MAX {
            let expected = widths.contains(&from) && widths.contains(&to) && from <= to;
            let decoded = decode_integer_extension(&[7, 7, from, to]);
            assert_eq!(decoded.is_ok(), expected, "{from} -> {to}");
        }
    }
}
