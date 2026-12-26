//! Bounded wire adapter for the typed declaration carrier inside a sidecar.
//!
//! Human-readable formats (JSON fixtures and diagnostics) preserve JSON framing.
//! Binary sidecars (Schema v50+ / M2C-5 & M4A) use depth-bounded bincode with
//! explicit byte-budget and recursion-depth guards checked BEFORE constructing
//! any AST node, avoiding `stacker` and ~100+ MB of verbose JSON overhead.
use serde::{Deserialize, Deserializer, Serializer, de::Error as _, ser::Error as _};
use verum_ast::{FunctionDecl, TypeDecl};
use verum_common::Text;

const MAX_SIGNATURE_BYTES: usize = 1024 * 1024;
const MAX_SIGNATURE_DEPTH: usize = 128;

pub(super) trait Declaration: serde::Serialize + serde::de::DeserializeOwned {
    fn validate(&self) -> Result<(), Text>;
}
impl Declaration for std::sync::Arc<FunctionDecl> {
    fn validate(&self) -> Result<(), Text> {
        // This field is decoded before its containing descriptor is available.
        // Descriptor admission checks the actual parent after structural validation.
        verum_ast::source_signature::validate_source_signature(
            self,
            verum_ast::source_signature::checked_static_borrowed_parameter_results(self).is_some()
                || verum_ast::source_signature::checked_implementation_parameter_results(self)
                    .is_some(),
        )
    }
}
impl Declaration for TypeDecl {
    fn validate(&self) -> Result<(), Text> {
        verum_ast::source_signature::validate_source_type_declaration(self)
    }
}

fn parse_json<T: Declaration>(payload: &str) -> Result<T, Text> {
    if payload.len() > MAX_SIGNATURE_BYTES {
        return Err("metadata source signature exceeds its byte budget".into());
    }
    // JSON's recursion guard remains enabled, before constructing the AST.
    let signature: T = serde_json::from_str(payload)
        .map_err(|error| Text::from(format!("invalid metadata source signature: {error}")))?;
    signature.validate()?;
    Ok(signature)
}

fn parse_binary<T: Declaration>(payload: &[u8]) -> Result<T, Text> {
    let signature: T = verum_ast::bounded_bincode::decode_bounded(
        payload,
        MAX_SIGNATURE_BYTES,
        MAX_SIGNATURE_DEPTH,
        "metadata source signature",
    )?;
    signature.validate()?;
    Ok(signature)
}

fn encode_binary<T: Declaration>(signature: &T) -> Result<Vec<u8>, Text> {
    signature.validate()?;
    verum_ast::bounded_bincode::encode_bounded(
        signature,
        MAX_SIGNATURE_BYTES,
        MAX_SIGNATURE_DEPTH,
        "metadata source signature",
    )
}

pub(super) fn serialize<T: Declaration, S: Serializer>(
    signature: &Option<T>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let Some(signature) = signature else {
        return serializer.serialize_none();
    };
    if serializer.is_human_readable() {
        signature.validate().map_err(S::Error::custom)?;
        let payload = serde_json::to_string(signature).map_err(S::Error::custom)?;
        if payload.len() > MAX_SIGNATURE_BYTES {
            return Err(S::Error::custom(
                "metadata source signature exceeds its byte budget",
            ));
        }
        if !verum_ast::source_implementation::json_nesting_depth_within(
            payload.as_bytes(),
            MAX_SIGNATURE_DEPTH,
        ) {
            return Err(S::Error::custom(
                "invalid metadata source signature: recursion limit exceeded",
            ));
        }
        return serializer.serialize_some(&payload);
    }
    let payload = encode_binary(signature).map_err(S::Error::custom)?;
    serializer.serialize_some(&payload)
}

pub(super) fn deserialize<'de, T: Declaration, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<T>, D::Error> {
    if deserializer.is_human_readable() {
        let payload = Option::<Text>::deserialize(deserializer)?;
        return payload
            .as_ref()
            .map(|payload| parse_json(payload).map_err(D::Error::custom))
            .transpose();
    }
    let payload = Option::<Vec<u8>>::deserialize(deserializer)?;
    payload
        .as_deref()
        .map(|payload| parse_binary(payload).map_err(D::Error::custom))
        .transpose()
}
