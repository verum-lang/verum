use super::storage_operands;

#[test]
fn storage_leaf_requires_three_registers_and_an_exclusive_owner() {
    let owner = 1u64 | 1u64 << 5;
    for operands in [[2, 0, 1], [3, 5, 4]] {
        assert_eq!(storage_operands(&operands, 6, owner), Some(()));
    }
    for operands in [
        &[][..],
        &[2, 0],
        &[2, 0, 0x80],
        &[2, 0, 1, 3],
        &[6, 0, 1],
        &[2, 6, 1],
        &[2, 0, 6],
        &[2, 0x80, 128, 1],
        &[2, 3, 1],
        &[5, 0, 1],
        &[2, 0, 5],
    ] {
        assert_eq!(storage_operands(operands, 6, owner), None, "{operands:?}");
    }
}
