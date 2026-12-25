//! Program output is opaque. Compare before decoding, including any progress-
//! shaped text, NUL bytes, carriage returns and an unequal final newline.

/// Zero-based byte offset and one-based line of the first difference.
pub(super) fn difference(left: &[u8], right: &[u8]) -> Option<(usize, usize)> {
    let offset = left
        .iter()
        .zip(right)
        .position(|(a, b)| a != b)
        .or_else(|| (left.len() != right.len()).then(|| left.len().min(right.len())))?;
    let line = left[..offset].iter().filter(|&&b| b == b'\n').count() + 1;
    Some((offset, line))
}
