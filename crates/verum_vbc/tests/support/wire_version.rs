//! A format break retires complete wire images. Keep testing individual
//! instruction floors separately on the in-memory representation.
use verum_vbc::{
    VbcError, VbcModule,
    deserialize::{deserialize_module, deserialize_module_validated},
    error::VbcResult,
    format::{VERSION_MAJOR, VERSION_MINOR},
    validate::validate_module,
};

pub fn assert_retired(bytes: &[u8]) {
    let requested = u16::from_le_bytes(bytes[6..8].try_into().unwrap());
    assert!(requested < VERSION_MINOR);
    for result in [deserialize_module(bytes), deserialize_module_validated(bytes)] {
        assert!(matches!(result, Err(VbcError::UnsupportedVersion {
            major: VERSION_MAJOR,
            minor,
            supported_major: VERSION_MAJOR,
            supported_minor: VERSION_MINOR,
        }) if minor == requested), "expected version rejection at {requested}, got {result:?}");
    }
}

#[allow(dead_code)]
pub fn probe_floor(current: &[u8], minor: u16) -> VbcResult<VbcModule> {
    // Decode exclusively through the current reader. Never relabel old
    // payloads as current or bypass instruction validation.
    assert_eq!(&current[6..8], &VERSION_MINOR.to_le_bytes());
    if minor == VERSION_MINOR {
        return deserialize_module_validated(current);
    }
    let mut retired = current.to_vec();
    retired[6..8].copy_from_slice(&minor.to_le_bytes());
    assert_retired(&retired);
    let mut module = deserialize_module(current)?;
    module.header.version_minor = minor;
    validate_module(&module)?;
    Ok(module)
}
