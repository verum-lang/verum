//! Dispatcher tests use local model files and never contact a model hub.
use verum_vbc::interpreter::kernel::tokenizer::*;

#[cfg(feature = "tokenizers")]
mod local {
    use super::*;
    use std::fs;
    use tempfile::tempdir;

    #[test]
    fn bpe_rank_order_and_invalid_files() {
        let dir = tempdir().unwrap();
        let vocab = dir.path().join("vocab.json");
        let ranks = dir.path().join("merges.txt");
        let load = || dispatch_tokenizer_load_bpe(vocab.to_str().unwrap(), ranks.to_str().unwrap());
        assert!(load().is_none());
        fs::write(&vocab, r#"{"a":0,"b":1,"c":2,"ab":3,"bc":4}"#).unwrap();
        fs::write(&ranks, "#version: 0.2\r\nb c\r\na b\r\n").unwrap();
        let tokenizer = load().unwrap();
        assert_eq!(tokenizer.vocab_size, 5);
        assert_eq!(tokenizer.tokenizer_type, TokenizerType::Bpe);
        assert_eq!(
            dispatch_tokenizer_encode(&tokenizer, "abc").unwrap(),
            [0, 4]
        );
        assert_eq!(dispatch_tokenizer_decode(&tokenizer, &[4]).unwrap(), "bc");
        assert!(dispatch_tokenizer_decode(&tokenizer, &[0, 5, 4]).is_none());
        assert!(dispatch_tokenizer_decode_batch(&tokenizer, &[vec![1], vec![5]]).is_none());
        for invalid in ["a", "a b c", "a x", "b a"] {
            fs::write(&ranks, invalid).unwrap();
            assert!(load().is_none(), "{invalid}");
        }
        fs::write(&ranks, "").unwrap();
        for invalid in [
            "{}",
            r#"{"a":3}"#,
            r#"{"a":0,"b":0}"#,
            r#"{"a":4294967295}"#,
        ] {
            fs::write(&vocab, invalid).unwrap();
            assert!(load().is_none(), "{invalid}");
        }
    }

    #[test]
    fn local_pipeline_preserves_specials_and_batch_padding() {
        let dir = tempdir().unwrap();
        let path = dir.path().join("tokenizer.json");
        fs::write(
            &path,
            r#"{
            "version":"2.0","added_tokens":[],"normalizer":null,"piece_normalizer":null,
            "pre_tokenizer":null, "decoder":null,
            "post_processor":{"type":"TemplateProcessing",
               "single":[{"ids":[0]},{"seq":"A"},{"ids":[1]}],
               "pair":[{"seq":"A"},{"seq":"B","type_id":1}]},
            "padding":{"strategy":"BatchLongest","direction":"Right","pad_id":0,
                       "pad_token":"a","pad_type_id":0,"pad_to_multiple_of":null},
            "model":{"type":"BPE","byte_level":false,
                     "vocab":{"a":0,"b":1,"ab":2},"merges":[["a","b"]]}
        }"#,
        )
        .unwrap();
        for input in [dir.path(), path.as_path()] {
            let tokenizer = dispatch_tokenizer_load_pretrained(input.to_str().unwrap()).unwrap();
            assert_eq!(tokenizer.tokenizer_type, TokenizerType::Pretrained);
            assert_eq!(
                dispatch_tokenizer_encode_special(&tokenizer, "ab", true).unwrap(),
                [0, 2, 1]
            );
            assert_eq!(
                dispatch_tokenizer_encode_special(&tokenizer, "ab", false).unwrap(),
                [2]
            );
            let enc = dispatch_tokenizer_encode_batch(&tokenizer, &["ab", "ba", "a"]).unwrap();
            assert_eq!(enc, [vec![2, 0], vec![1, 0], vec![0, 0]]);
            assert_eq!(
                dispatch_tokenizer_decode_batch(&tokenizer, &enc).unwrap(),
                ["ab a", "b a", "a a"]
            );
            assert!(
                dispatch_tokenizer_encode_batch(&tokenizer, &[])
                    .unwrap()
                    .is_empty()
            );
        }
        assert!(dispatch_tokenizer_load_spm(path.to_str().unwrap()).is_none());
        let source = fs::read_to_string(&path).unwrap();
        for invalid in [
            source.replace(r#""pad_id":0"#, r#""pad_id":3"#),
            source.replace(r#""ids":[1]"#, r#""ids":[3]"#),
        ] {
            fs::write(&path, invalid).unwrap();
            assert!(dispatch_tokenizer_load_pretrained(path.to_str().unwrap()).is_none());
        }
    }

    #[test]
    fn published_hugging_face_json_with_string_merges() {
        let dir = tempdir().unwrap();
        let path = dir.path().join("tokenizer.json");
        fs::write(
            &path,
            r#"{
            "version":"1.0", "truncation":null, "padding":null, "added_tokens":[],
            "normalizer":null, "pre_tokenizer":null, "post_processor":null, "decoder":null,
            "model":{"type":"BPE","dropout":null,"unk_token":null,
                     "continuing_subword_prefix":null,"end_of_word_suffix":null,
                     "fuse_unk":false,"byte_fallback":false,"ignore_merges":false,
                     "vocab":{"λ":0,"x":1,"λx":2},"merges":["λ x"]}
        }"#,
        )
        .unwrap();
        let tokenizer = dispatch_tokenizer_load_pretrained(path.to_str().unwrap()).unwrap();
        assert_eq!(dispatch_tokenizer_encode(&tokenizer, "λx").unwrap(), [2]);
        assert_eq!(dispatch_tokenizer_decode(&tokenizer, &[2]).unwrap(), "λx");
    }

    #[test]
    fn unigram_loading_never_substitutes_a_sibling_model() {
        let dir = tempdir().unwrap();
        let path = dir.path().join("tokenizer.json");
        assert!(dispatch_tokenizer_load_pretrained(dir.path().to_str().unwrap()).is_none());
        assert!(dispatch_tokenizer_load_spm(path.to_str().unwrap()).is_none());
        fs::write(
            &path,
            r#"{
            "version":"2.0","added_tokens":[],"normalizer":null,"piece_normalizer":null,
            "pre_tokenizer":null,"post_processor":null,"decoder":null,"padding":null,
            "model":{"type":"Unigram","unk_id":0,"byte_fallback":false,
                     "vocab":[["<unk>",0.0],["a",-1.0],["ab",-0.5]]}
        }"#,
        )
        .unwrap();
        let tokenizer = dispatch_tokenizer_load_spm(path.to_str().unwrap()).unwrap();
        assert_eq!(tokenizer.tokenizer_type, TokenizerType::SentencePiece);
        assert_eq!(
            dispatch_tokenizer_spm_encode(&tokenizer, "ab").unwrap(),
            [2]
        );
        assert_eq!(
            dispatch_tokenizer_spm_decode(&tokenizer, &[2]).unwrap(),
            "ab"
        );
        let missing = dir.path().join("other.model");
        assert!(dispatch_tokenizer_load_spm(missing.to_str().unwrap()).is_none());
        fs::write(&missing, "not a model").unwrap();
        assert!(dispatch_tokenizer_load_spm(missing.to_str().unwrap()).is_none());
        fs::write(&path, "{}").unwrap();
        assert!(dispatch_tokenizer_load_pretrained(path.to_str().unwrap()).is_none());
    }
}

#[cfg(not(feature = "tokenizers"))]
#[test]
fn invalid_byte_or_utf8_rejects_the_whole_batch() {
    let tokenizer = dispatch_tokenizer_load_pretrained("bytes").unwrap();
    for invalid in [vec![65, 256, 66], vec![255]] {
        assert!(dispatch_tokenizer_decode(&tokenizer, &invalid).is_none());
        assert!(
            dispatch_tokenizer_decode_batch(&tokenizer, &[vec![65], invalid, vec![66]]).is_none()
        );
    }
}
