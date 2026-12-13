//! The same envelope is consumed by validation and both native analyses.
use verum_vbc::{Reg, encoding::decode_raw_pointer_operands};

#[test]
fn raw_pointer_layout_is_optional_and_consumes_one_complete_register() {
    assert_eq!(
        decode_raw_pointer_operands(&[1, 2]).unwrap(),
        (Reg(1), Reg(2), None)
    );
    assert_eq!(
        decode_raw_pointer_operands(&[1, 2, 3]).unwrap(),
        (Reg(1), Reg(2), Some(Reg(3)))
    );
    assert_eq!(
        decode_raw_pointer_operands(&[0x81, 3, 0x82, 4, 0x83, 5]).unwrap(),
        (Reg(259), Reg(516), Some(Reg(773)))
    );
    for malformed in [&[][..], &[1], &[1, 0x81], &[1, 2, 0x81], &[1, 2, 3, 4]] {
        assert!(decode_raw_pointer_operands(malformed).is_err());
    }
}
