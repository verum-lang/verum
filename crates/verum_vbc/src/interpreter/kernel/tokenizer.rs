//! Tokenizer integration for VBC interpreter.
//!
//! This module provides tokenization support using the HuggingFace tokenizers library.
//! When the `tokenizers` feature is disabled, stub implementations are provided that
//! fall back to simple byte encoding/decoding.
//!
//! # Supported Tokenizers
//!
//! - **BPE (Byte-Pair Encoding)**: Load from vocab.json and merges.txt files
//! - **Pretrained**: Load a local Hugging Face tokenizer JSON file or directory
//! - **SentencePiece**: Load an exported Unigram JSON pipeline
//!
//! Model loading is local. A repository name does not initiate a Hub download.

/// Tokenizer handle for BPE or SentencePiece tokenizers.
///
/// When the `tokenizers` feature is enabled, this wraps a real HuggingFace tokenizer.
/// Otherwise, it's a stub that tracks metadata only.
pub struct TokenizerHandle {
    /// The tokenizer type.
    pub tokenizer_type: TokenizerType,
    /// Vocabulary size (for validation).
    pub vocab_size: usize,
    /// The underlying tokenizer (when feature enabled).
    #[cfg(feature = "tokenizers")]
    pub inner: tokenizers::Tokenizer,
}

/// Tokenizer type enum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenizerType {
    /// Byte-Pair Encoding tokenizer.
    Bpe,
    /// SentencePiece tokenizer.
    SentencePiece,
    /// Pretrained tokenizer (loaded from local JSON).
    Pretrained,
}

// =============================================================================
// Feature-gated implementations using HuggingFace tokenizers
// =============================================================================

#[cfg(feature = "tokenizers")]
mod real_impl {
    use super::*;
    use std::fs::File;
    use std::io::{BufRead, BufReader};
    use std::path::Path;
    use tokenizers::models::bpe::{BPE, BpeConfig};
    use tokenizers::pipeline::{Model, PreTokenizer};
    use tokenizers::{DecodeOptions, EncodeOptions, Tokenizer};

    // VBC consumers use the reported size as an embedding table dimension. Prove
    // the ID range once on load, including added tokens, so decoding an invalid
    // ID cannot silently omit it. Bound scratch allocation by the entry count.
    fn validate_ids(size: usize, ids: impl Iterator<Item = u32>) -> Option<()> {
        let mut seen = vec![false; size];
        for id in ids {
            if std::mem::replace(seen.get_mut(id as usize)?, true) {
                return None;
            }
        }
        (size != 0 && seen.iter().all(|&present| present)).then_some(())
    }

    pub fn load_bpe(vocab_path: &str, merges_path: &str) -> Option<TokenizerHandle> {
        let mut config = BpeConfig::default();
        config.vocab =
            serde_json::from_reader(BufReader::new(File::open(vocab_path).ok()?)).ok()?;
        let vocab_size = config.vocab.len();
        validate_ids(vocab_size, config.vocab.values().copied())?;

        // The two-file format defines merge ranks in line order. The BPE
        // builder resolves both operands and the merged token in the vocabulary.
        for line in BufReader::new(File::open(merges_path).ok()?).lines() {
            let line = line.ok()?;
            if line.is_empty() || line.starts_with("#version:") {
                continue;
            }
            let (left, right) = line.split_once(' ')?;
            if left.is_empty() || right.is_empty() || right.contains(' ') {
                return None;
            }
            config.merges.push((left.to_owned(), right.to_owned()));
        }
        let model = BPE::from_config(config).ok()?;
        let inner = Tokenizer::from_parts(
            Default::default(),
            Default::default(),
            None,
            PreTokenizer::None,
            Model::BPE(model),
            Default::default(),
            None,
            Default::default(),
            None,
            None,
        );
        Some(TokenizerHandle {
            tokenizer_type: TokenizerType::Bpe,
            vocab_size,
            inner,
        })
    }

    fn load_json(path: &str, tokenizer_type: TokenizerType) -> Option<TokenizerHandle> {
        let path = Path::new(path);
        let inner = if path.is_dir() {
            tokenizers::from_file(path.join("tokenizer.json"))
        } else if path.extension().is_some_and(|ext| ext == "json") {
            tokenizers::from_file(path)
        } else {
            // A native SentencePiece protobuf is not a JSON pipeline. Never
            // replace the requested file with an unrelated sibling model.
            return None;
        }
        .ok()?;
        if tokenizer_type == TokenizerType::SentencePiece
            && !matches!(inner.get_model(), Model::Unigram(_))
        {
            return None;
        }
        let vocab_size = inner.get_vocab_size(true);
        validate_ids(vocab_size, inner.get_vocab(true).map(|(_, id)| id))?;

        // Padding and templates can introduce IDs independently of the model.
        // Check them now instead of returning an unusable embedding index.
        if inner
            .get_padding()
            .is_some_and(|p| p.pad_id as usize >= vocab_size)
        {
            return None;
        }
        let processor = inner.get_post_processor();
        for template in [processor.single(), processor.pair()] {
            for run in [&template.prefix, &template.infix, &template.suffix] {
                if run
                    .iter()
                    .any(|(token, _)| token.id() as usize >= vocab_size)
                {
                    return None;
                }
            }
        }
        Some(TokenizerHandle {
            tokenizer_type,
            vocab_size,
            inner,
        })
    }

    pub fn load_pretrained(model_name: &str) -> Option<TokenizerHandle> {
        load_json(model_name, TokenizerType::Pretrained)
    }

    pub fn load_spm(model_path: &str) -> Option<TokenizerHandle> {
        load_json(model_path, TokenizerType::SentencePiece)
    }

    pub fn encode(tokenizer: &TokenizerHandle, text: &str) -> Option<Vec<u32>> {
        encode_with_special_tokens(tokenizer, text, false)
    }

    pub fn decode(tokenizer: &TokenizerHandle, tokens: &[u32]) -> Option<String> {
        if tokens.iter().any(|&id| id as usize >= tokenizer.vocab_size) {
            return None;
        }
        tokenizer
            .inner
            .decode(tokens, &DecodeOptions::default())
            .ok()
    }

    pub fn encode_with_special_tokens(
        tokenizer: &TokenizerHandle,
        text: &str,
        add_special_tokens: bool,
    ) -> Option<Vec<u32>> {
        let options = EncodeOptions::default().with_add_special_tokens(add_special_tokens);
        let encodings = tokenizer.inner.encode(text, &options).wait().ok()?;
        let [encoding] = encodings.as_slice() else {
            return None;
        };
        Some(encoding.ids().to_vec())
    }

    pub fn encode_batch(tokenizer: &TokenizerHandle, texts: &[&str]) -> Option<Vec<Vec<u32>>> {
        // A single batch preserves configured padding across examples.
        let encodings = tokenizer
            .inner
            .encode(texts, &EncodeOptions::no_specials())
            .wait()
            .ok()?;
        Some(encodings.iter().map(|e| e.ids().to_vec()).collect())
    }

    pub fn decode_batch(
        tokenizer: &TokenizerHandle,
        token_sequences: &[Vec<u32>],
    ) -> Option<Vec<String>> {
        token_sequences
            .iter()
            .map(|ids| decode(tokenizer, ids))
            .collect()
    }
}

// =============================================================================
// Stub implementations (when tokenizers feature is disabled)
// =============================================================================

#[cfg(not(feature = "tokenizers"))]
mod stub_impl {
    use super::*;

    /// The vocabulary this fallback actually implements.
    ///
    /// `encode` below maps text through `str::bytes`, so every id it can
    /// produce lies in `0..=255` — a vocabulary of exactly 256.  The loaders
    /// previously reported 50257 (GPT-2) and 32000 (LLaMA): sizes of
    /// vocabularies they never read, since none of them opens its path.  That
    /// is a false statement a caller acts on rather than a harmless placeholder
    /// — an embedding table or logits row sized from it is ~200x wider than
    /// anything this tokenizer can index, and no id above 255 ever arrives to
    /// contradict it.
    const STUB_VOCAB_SIZE: usize = 256;

    /// Stub: byte-level fallback; the vocab and merges files are not read.
    pub fn load_bpe(_vocab_path: &str, _merges_path: &str) -> Option<TokenizerHandle> {
        Some(TokenizerHandle {
            tokenizer_type: TokenizerType::Bpe,
            vocab_size: STUB_VOCAB_SIZE,
        })
    }

    /// Stub: byte-level fallback; the model name selects nothing.
    pub fn load_pretrained(_model_name: &str) -> Option<TokenizerHandle> {
        Some(TokenizerHandle {
            tokenizer_type: TokenizerType::Pretrained,
            vocab_size: STUB_VOCAB_SIZE,
        })
    }

    /// Stub: byte-level fallback; the model file is not read.
    pub fn load_spm(_model_path: &str) -> Option<TokenizerHandle> {
        Some(TokenizerHandle {
            tokenizer_type: TokenizerType::SentencePiece,
            vocab_size: STUB_VOCAB_SIZE,
        })
    }

    /// Stub: Encode text to bytes as tokens.
    pub fn encode(_tokenizer: &TokenizerHandle, text: &str) -> Option<Vec<u32>> {
        Some(text.bytes().map(|b| b as u32).collect())
    }

    /// Stub: Decode tokens as bytes to text.
    pub fn decode(_tokenizer: &TokenizerHandle, tokens: &[u32]) -> Option<String> {
        let bytes = tokens
            .iter()
            .copied()
            .map(u8::try_from)
            .collect::<Result<_, _>>()
            .ok()?;
        String::from_utf8(bytes).ok()
    }

    /// Stub: Encode with special tokens (same as encode).
    pub fn encode_with_special_tokens(
        tokenizer: &TokenizerHandle,
        text: &str,
        _add_special_tokens: bool,
    ) -> Option<Vec<u32>> {
        encode(tokenizer, text)
    }

    /// Stub: Batch encode (encodes each individually).
    pub fn encode_batch(tokenizer: &TokenizerHandle, texts: &[&str]) -> Option<Vec<Vec<u32>>> {
        texts.iter().map(|text| encode(tokenizer, text)).collect()
    }

    /// Stub: Batch decode (decodes each individually).
    pub fn decode_batch(
        tokenizer: &TokenizerHandle,
        token_sequences: &[Vec<u32>],
    ) -> Option<Vec<String>> {
        token_sequences
            .iter()
            .map(|ids| decode(tokenizer, ids))
            .collect()
    }
}

// =============================================================================
// Public dispatch functions (unified API)
// =============================================================================

#[cfg(feature = "tokenizers")]
use real_impl as impl_mod;
#[cfg(not(feature = "tokenizers"))]
use stub_impl as impl_mod;

/// Load BPE tokenizer from vocabulary and merges files.
///
/// # Arguments
/// * `vocab_path` - Path to vocab.json file
/// * `merges_path` - Path to merges.txt file
///
/// # Returns
/// A tokenizer handle, or None if loading fails.
#[inline]
pub fn dispatch_tokenizer_load_bpe(vocab_path: &str, merges_path: &str) -> Option<TokenizerHandle> {
    impl_mod::load_bpe(vocab_path, merges_path)
}

/// Load a local tokenizer JSON pipeline.
///
/// # Arguments
/// * `model_name` - Local JSON file or directory containing tokenizer.json
///
/// # Returns
/// A tokenizer handle, or None if loading fails.
#[inline]
pub fn dispatch_tokenizer_load_pretrained(model_name: &str) -> Option<TokenizerHandle> {
    impl_mod::load_pretrained(model_name)
}

/// Load an exported SentencePiece Unigram pipeline.
///
/// # Arguments
/// * `model_path` - Local JSON file or directory containing tokenizer.json
///
/// # Returns
/// A tokenizer handle, or None if loading fails.
#[inline]
pub fn dispatch_tokenizer_load_spm(model_path: &str) -> Option<TokenizerHandle> {
    impl_mod::load_spm(model_path)
}

/// Encode text to tokens.
///
/// # Arguments
/// * `tokenizer` - The tokenizer handle
/// * `text` - The text to encode
///
/// # Returns
/// A vector of token IDs, or None if encoding fails.
#[inline]
pub fn dispatch_tokenizer_encode(tokenizer: &TokenizerHandle, text: &str) -> Option<Vec<u32>> {
    impl_mod::encode(tokenizer, text)
}

/// Decode tokens to text.
///
/// # Arguments
/// * `tokenizer` - The tokenizer handle
/// * `tokens` - The token IDs to decode
///
/// # Returns
/// The decoded text, or None if decoding fails.
#[inline]
pub fn dispatch_tokenizer_decode(tokenizer: &TokenizerHandle, tokens: &[u32]) -> Option<String> {
    impl_mod::decode(tokenizer, tokens)
}

/// Encode with SentencePiece (alias for encode).
#[inline]
pub fn dispatch_tokenizer_spm_encode(tokenizer: &TokenizerHandle, text: &str) -> Option<Vec<u32>> {
    impl_mod::encode(tokenizer, text)
}

/// Decode with SentencePiece (alias for decode).
#[inline]
pub fn dispatch_tokenizer_spm_decode(
    tokenizer: &TokenizerHandle,
    tokens: &[u32],
) -> Option<String> {
    impl_mod::decode(tokenizer, tokens)
}

/// Encode text with optional special tokens.
#[inline]
pub fn dispatch_tokenizer_encode_special(
    tokenizer: &TokenizerHandle,
    text: &str,
    add_special_tokens: bool,
) -> Option<Vec<u32>> {
    impl_mod::encode_with_special_tokens(tokenizer, text, add_special_tokens)
}

/// Batch encode multiple texts.
#[inline]
pub fn dispatch_tokenizer_encode_batch(
    tokenizer: &TokenizerHandle,
    texts: &[&str],
) -> Option<Vec<Vec<u32>>> {
    impl_mod::encode_batch(tokenizer, texts)
}

/// Batch decode multiple token sequences.
#[inline]
pub fn dispatch_tokenizer_decode_batch(
    tokenizer: &TokenizerHandle,
    token_sequences: &[Vec<u32>],
) -> Option<Vec<String>> {
    impl_mod::decode_batch(tokenizer, token_sequences)
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(all(test, not(feature = "tokenizers")))]
mod tests {
    use super::*;

    /// Test that stub implementations work correctly (when tokenizers feature is disabled).
    mod stub_tests {
        use super::*;

        #[test]
        fn test_stub_tokenizer_encode_decode() {
            // Stub always returns a handle
            let handle = dispatch_tokenizer_load_pretrained("test-model").unwrap();

            // Encode - stub returns byte encoding
            let tokens = dispatch_tokenizer_encode(&handle, "hello").unwrap();
            assert_eq!(tokens, vec![104, 101, 108, 108, 111]); // "hello" as bytes

            // Decode should roundtrip for ASCII
            let decoded = dispatch_tokenizer_decode(&handle, &tokens).unwrap();
            assert_eq!(decoded, "hello");
        }

        /// The loaders report a vocabulary without reading any file, so the
        /// number they give must describe the tokenizer that actually runs.
        /// They previously reported GPT-2's 50257 and LLaMA's 32000 while
        /// encoding through `str::bytes`, which can only ever index 256.
        #[test]
        fn stub_reports_the_vocabulary_it_can_actually_index() {
            for handle in [
                dispatch_tokenizer_load_bpe("vocab.json", "merges.txt").unwrap(),
                dispatch_tokenizer_load_pretrained("gpt2").unwrap(),
                dispatch_tokenizer_load_spm("model.spm").unwrap(),
            ] {
                assert_eq!(
                    handle.vocab_size, 256,
                    "a byte-level fallback has a byte vocabulary, whatever file it was pointed at"
                );
                let tokens = dispatch_tokenizer_encode(&handle, "hello, мир").unwrap();
                assert!(
                    tokens.iter().all(|t| (*t as usize) < handle.vocab_size),
                    "every id encode emits must be indexable by the reported size: {tokens:?}"
                );
            }
        }

        #[test]
        fn test_tokenizer_types() {
            // Stubs always succeed regardless of file existence
            let bpe = dispatch_tokenizer_load_bpe("vocab.json", "merges.txt").unwrap();
            assert_eq!(bpe.tokenizer_type, TokenizerType::Bpe);

            let pretrained = dispatch_tokenizer_load_pretrained("gpt2").unwrap();
            assert_eq!(pretrained.tokenizer_type, TokenizerType::Pretrained);

            let spm = dispatch_tokenizer_load_spm("model.spm").unwrap();
            assert_eq!(spm.tokenizer_type, TokenizerType::SentencePiece);
        }

        #[test]
        fn test_batch_operations() {
            let handle = dispatch_tokenizer_load_pretrained("test").unwrap();

            let texts = ["hello", "world"];
            let batch_encoded = dispatch_tokenizer_encode_batch(&handle, &texts).unwrap();

            assert_eq!(batch_encoded.len(), 2);

            let batch_decoded = dispatch_tokenizer_decode_batch(&handle, &batch_encoded).unwrap();
            assert_eq!(batch_decoded.len(), 2);
            assert_eq!(batch_decoded[0], "hello");
            assert_eq!(batch_decoded[1], "world");
        }
    }
}
