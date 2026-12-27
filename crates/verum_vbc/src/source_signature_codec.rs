//! Bounded declaration-only AST carriers for VBC 2.30 and 2.31.

pub(crate) mod table;

use crate::error::{VbcError, VbcResult};
use serde::{Serialize, de::DeserializeOwned};
use verum_ast::{FunctionDecl, TypeDecl};
use verum_common::Text;

pub(crate) const MAX_SOURCE_SIGNATURE_BYTES: usize = 1024 * 1024;
pub(crate) const MAX_INHERENT_IMPLEMENTATIONS: usize = 4096;

fn encode_payload<T: Serialize + DeserializeOwned>(
    declaration: &T,
    validate: impl Fn(&T) -> Result<(), Text> + Copy,
) -> VbcResult<Vec<u8>> {
    validate(declaration).map_err(|message| VbcError::Serialization(message.to_string()))?;
    let bytes = serde_json::to_vec(declaration)
        .map_err(|error| VbcError::Serialization(error.to_string()))?;
    if bytes.len() > MAX_SOURCE_SIGNATURE_BYTES {
        return Err(VbcError::Serialization(
            "source declaration exceeds byte budget".into(),
        ));
    }
    if !verum_ast::source_implementation::json_nesting_depth_within(&bytes, 128) {
        return Err(VbcError::Serialization(
            "source declaration exceeds JSON recursion limit".into(),
        ));
    }
    Ok(bytes)
}

fn decode_payload<T: DeserializeOwned>(
    bytes: &[u8],
    validate: impl Fn(&T) -> Result<(), Text>,
) -> VbcResult<T> {
    if bytes.len() > MAX_SOURCE_SIGNATURE_BYTES {
        return Err(VbcError::Deserialization(
            "source declaration exceeds byte budget".into(),
        ));
    }
    // Keep the JSON recursion limit enabled before constructing the typed AST.
    let declaration = serde_json::from_slice(bytes)
        .map_err(|error| VbcError::Deserialization(error.to_string()))?;
    validate(&declaration).map_err(|message| VbcError::Deserialization(message.to_string()))?;
    Ok(declaration)
}

pub(crate) fn encode(signature: &FunctionDecl, is_method: bool) -> VbcResult<Vec<u8>> {
    encode_payload(signature, |signature| {
        verum_ast::source_signature::validate_source_signature(signature, is_method)
    })
}

/// Check the declared feature level of an in-memory module in descriptor
/// order. Byte readers accept only the current format, so they never need
/// a second traversal of the source declarations.
#[cold]
pub(crate) fn check_declaration_versions(module: &crate::module::VbcModule) -> VbcResult<()> {
    use verum_ast::source_signature::{
        implementation_constraint_features, signature_constraint_features,
        type_declaration_constraint_features,
    };
    let minor = module.header.version_minor;
    let check_impl = |source: &verum_ast::source_implementation::AssociatedImplementationSource| {
        check_constraint_version(
            minor,
            source.declaration_ref().and_then(implementation_constraint_features),
        )
    };
    for ty in &module.types {
        for row in ty.protocols.iter().chain(&ty.blanket_implementations) {
            if let Some(source) = &row.source_implementation {
                check_impl(source)?;
            }
        }
        if let Some(decl) = &ty.source_declaration {
            check_constraint_version(minor, type_declaration_constraint_features(decl))?;
        }
        for source in &ty.source_inherent_implementations {
            check_impl(source)?;
        }
        if let Some(methods) = &ty.structural_context_methods {
            for method in methods {
                check_constraint_version(minor, signature_constraint_features(method))?;
            }
        }
    }
    for function in &module.functions {
        if let Some(signature) = &function.source_signature {
            check_constraint_version(minor, signature_constraint_features(signature))?;
        }
    }
    Ok(())
}

fn check_constraint_version(
    minor: u16,
    features: Result<verum_ast::source_signature::SourceConstraintFeatures, Text>,
) -> VbcResult<()> {
    let features = features.map_err(|error| VbcError::Deserialization(error.to_string()))?;
    if features.shared_receiver_mappers || features.payload_only_inputs {
        return Err(VbcError::Deserialization(
            "shared receiver mapper and payload-only input contracts require VBC 2.150; rebuild from source".into(),
        ));
    }
    if minor >= crate::format::CHECKED_PURE_WRITES_VERSION {
        return Ok(());
    }
    if minor < crate::format::PURE_CALLABLE_RESULTS_VERSION && features.pure_callable_results {
        return Err(VbcError::Deserialization(
            "pure callable result requirements require VBC 2.134; rebuild from source".into(),
        ));
    }
    if minor < crate::format::SCOPED_RECEIVER_VERSION && features.scoped_receiver {
        return Err(VbcError::Deserialization("scoped receiver borrows require VBC 2.132; rebuild from source".into()));
    }
    if minor < crate::format::SCOPED_BORROWS_VERSION && features.scoped_borrows {
        return Err(VbcError::Deserialization("scoped parameter borrows require VBC 2.131; rebuild from source".into()));
    }
    if minor < crate::format::DEPENDENT_TUPLE_INPUTS_VERSION && features.tuple_inputs {
        return Err(VbcError::Deserialization("named dependent tuple inputs require VBC 2.133; rebuild from source".into()));
    }
    if minor < crate::format::PURE_CALLABLES_VERSION && features.pure_callables {
        return Err(VbcError::Deserialization("pure callable types require VBC 2.130; rebuild from source".into()));
    }
    if minor < crate::format::DEPENDENT_CALLABLE_INPUTS_VERSION && features.callable_inputs {
        return Err(VbcError::Deserialization("named callable inputs require VBC 2.129; rebuild from source".into()));
    }
    if minor < crate::format::CAPTURED_CALLBACK_RESULTS_VERSION && features.captured_callback_results {
        return Err(VbcError::Deserialization("captured callback results require VBC 2.127; rebuild from source".into()));
    }
    if minor < crate::format::BUILTIN_RECEIVER_ARGUMENTS_VERSION && features.builtin_receiver_arguments {
        return Err(VbcError::Deserialization("builtin receiver arguments require VBC 2.126; rebuild from source".into()));
    }
    if minor < crate::format::BORROWED_INPUT_APPLICATIONS_VERSION && features.borrowed_input_applications {
        return Err(VbcError::Deserialization("selected borrowed input members require VBC 2.124; rebuild from source".into()));
    }
    if minor < crate::format::NOMINAL_AWAITED_RESULTS_VERSION && features.nominal_awaited_results {
        return Err(VbcError::Deserialization("poll requirements of owned nominal inputs require VBC 2.121; rebuild from source".into()));
    }
    if minor < crate::format::NESTED_CALLBACK_RESULTS_VERSION && features.nested_callback_results {
        return Err(VbcError::Deserialization(
            "nested callback results require VBC 2.119; rebuild from source".into(),
        ));
    }
    if minor < crate::format::DELEGATED_RECEIVER_RESULTS_VERSION && features.delegated_receiver_results {
        return Err(VbcError::Deserialization("delegated receiver results require VBC 2.118; rebuild from source".into()));
    }
    if minor < crate::format::CONSUMED_FACTORY_RESULT_VERSION && features.consumed_factory_result {
        return Err(VbcError::Deserialization("static result factory requires VBC 2.111; rebuild from source".into()));
    }
    if minor < crate::format::RETAINED_CALLBACK_RESULTS_VERSION && features.retained_callback_results {
        return Err(VbcError::Deserialization("retained callback input requirements require VBC 2.110; rebuild from source".into()));
    }
    if minor < crate::format::AWAITED_FACTORY_RESULTS_VERSION && features.awaited_factory_results {
        return Err(VbcError::Deserialization(
            "awaited factory results require VBC 2.109; rebuild from source".into(),
        ));
    }
    if minor < crate::format::IMPLEMENTATION_RECEIVER_APPLICATIONS_VERSION
        && features.implementation_receiver_applications
    {
        return Err(VbcError::Deserialization("consuming implementation receiver applications require VBC 2.108; rebuild from source".into()));
    }
    if minor < crate::format::AWAITED_PARAMETER_RESULTS_VERSION && features.awaited_parameter_results {
        return Err(VbcError::Deserialization("awaited parameter results require VBC 2.106; rebuild from source".into()));
    }
    if minor < crate::format::FORWARDED_BORROWED_CALL_VERSION && features.forwarded_borrowed_call {
        return Err(VbcError::Deserialization(
            "forwarded borrowed calls require VBC 2.105; rebuild from source".into(),
        ));
    }
    if minor < crate::format::IMPLEMENTATION_PARAMETER_RESULTS_VERSION
        && features.implementation_parameter_results
    {
        return Err(VbcError::Deserialization(
            "selected implementation parameter results require VBC 2.104; rebuild from source".into(),
        ));
    }
    if minor < crate::format::STATIC_BORROWED_PARAMETER_RESULTS_VERSION && features.static_borrowed_parameter_results {
        return Err(VbcError::Deserialization(
            "static borrowed parameter-result requirements require VBC 2.103; rebuild from source".into(),
        ));
    }
    if minor < crate::format::SOURCE_BORROWED_CALLBACK_RESULTS_VERSION && features.borrowed_callback_results {
        return Err(VbcError::Deserialization(
            "borrowed callback input requirements require VBC 2.99; rebuild from source".into(),
        ));
    }
    if minor < crate::format::SOURCE_CALLABLE_RESULTS_VERSION && features.callable_results {
        return Err(VbcError::Deserialization(
            "callable-result conditions require VBC 2.93; rebuild from source".into(),
        ));
    }
    if minor < crate::format::SOURCE_RECEIVER_RESULTS_VERSION && features.receiver_results {
        return Err(VbcError::Deserialization(
            "receiver-result conditions require VBC 2.91; rebuild from source".into(),
        ));
    }
    if minor < crate::format::SOURCE_CONSUMED_APPLICATIONS_VERSION && features.consumed_applications {
        return Err(VbcError::Deserialization(
            "applied consuming receivers require VBC 2.97; rebuild from source".into(),
        ));
    }
    if minor < crate::format::SOURCE_CONSUMED_CALL_ARGUMENTS_VERSION
        && features.consumed_call_arguments
    {
        return Err(VbcError::Deserialization(
            "consuming methods with arguments require VBC 2.96; rebuild from source".into(),
        ));
    }
    if minor < crate::format::SOURCE_CONSUMED_RESULTS_VERSION && features.consumed_results {
        return Err(VbcError::Deserialization(
            "consuming-result conditions require VBC 2.95; rebuild from source".into(),
        ));
    }
    if minor < crate::format::SOURCE_BORROWED_PARAMETER_RESULTS_VERSION && features.borrowed_parameter_results {
        return Err(VbcError::Deserialization(
            "borrowed parameter-result requirements require VBC 2.101; rebuild from source".into(),
        ));
    }
    if minor < crate::format::SOURCE_CONSUMED_RECEIVER_RESULTS_VERSION && features.consumed_receiver_results {
        return Err(VbcError::Deserialization(
            "projected receiver-result conditions require VBC 2.102; rebuild from source".into(),
        ));
    }
    if minor < crate::format::SOURCE_CONSTRAINT_CLASSIFICATION_VERSION
        && features.classified_predicates
    {
        return Err(VbcError::Deserialization(
            "source constraint classification is ambiguous before VBC 2.64; rebuild from source"
                .into(),
        ));
    }
    if minor < crate::format::CONSUMED_RECEIVER_BORROWS_VERSION && features.consumed_receiver_borrows {
        return Err(VbcError::Deserialization(
            "consuming receiver borrow checks require VBC 2.117; rebuild from source".into(),
        ));
    }
    if minor < crate::format::REBORROWED_FIELD_CALL_VERSION && features.reborrowed_field_call {
        return Err(VbcError::Deserialization(
            "calls through reference fields require VBC 2.116; rebuild from source".into(),
        ));
    }
    if minor < crate::format::SHARED_RECEIVER_ORIGIN_VERSION && features.shared_receiver_origin {
        return Err(VbcError::Deserialization(
            "shared receiver result origins require VBC 2.115; rebuild from source".into(),
        ));
    }
    if minor < crate::format::RECEIVER_WRITES_VERSION && features.receiver_writes {
        return Err(VbcError::Deserialization(
            "receiver write bounds require VBC 2.114; rebuild from source".into(),
        ));
    }
    if features.pure_writes {
        return Err(VbcError::Deserialization("checked pure writes require VBC 2.135; rebuild from source".into()));
    }
    Ok(())
}

pub(crate) fn decode(bytes: &[u8], is_method: bool) -> VbcResult<FunctionDecl> {
    let signature = decode_payload(bytes, |signature| {
        verum_ast::source_signature::validate_source_signature(signature, is_method)
    })?;
    verum_ast::source_signature::check_pure_write_evidence(&signature, is_method)
        .map_err(|reason| VbcError::Deserialization(reason.to_string()))?;
    if verum_ast::source_signature::needs_pure_callable_results(&signature) {
        if verum_ast::source_signature::checked_callable_results(&signature).is_none()
            && !verum_ast::source_signature::has_protocol_pure_callable_results(&signature)
        {
            return Err(VbcError::Deserialization(
                "pure callable result requirements missing; rebuild from the checked declaration".into(),
            ));
        }
    }
    Ok(signature)
}

pub(crate) fn encode_type(declaration: &TypeDecl) -> VbcResult<Vec<u8>> {
    encode_payload(
        declaration,
        verum_ast::source_signature::validate_source_type_declaration,
    )
}

pub(crate) fn decode_type(bytes: &[u8]) -> VbcResult<TypeDecl> {
    let declaration = decode_payload(
        bytes,
        verum_ast::source_signature::validate_source_type_declaration,
    )?;
    verum_ast::source_signature::validate_protocol_pure_callable_results(&declaration)
        .map_err(|error| VbcError::Deserialization(error.to_string()))?;
    Ok(declaration)
}

/// The shared source carrier validates both syntax and bounded decoding.
pub(crate) fn encode_implementation(
    source: &verum_ast::source_implementation::AssociatedImplementationSource,
) -> VbcResult<Vec<u8>> {
    source
        .encode_for_replay()
        .map(Into::into)
        .map_err(|reason| VbcError::Serialization(reason.to_string()))
}
pub(crate) fn decode_implementation(
    bytes: &[u8],
) -> VbcResult<verum_ast::source_implementation::AssociatedImplementationSource> {
    let source = verum_ast::source_implementation::AssociatedImplementationSource::decode_for_replay(bytes)
        .map_err(|reason| VbcError::Deserialization(reason.to_string()))?;
    check_implementation_evidence(&source)
        .map_err(|reason| VbcError::Deserialization(reason.to_string()))?;
    Ok(source)
}

/// The carrier is immutable and bounded, but an implementation method
/// cannot inherit the pure-write exemption of a protocol requirement.
pub(crate) fn check_implementation_evidence(
    source: &verum_ast::source_implementation::AssociatedImplementationSource,
) -> Result<(), Text> {
    let implementation = source.declaration_ref()?;
    for item in &implementation.items {
        if let verum_ast::decl::ImplItemKind::Function(function) = &item.kind {
            verum_ast::source_signature::check_pure_write_evidence(function, false)?;
        }
    }
    Ok(())
}
