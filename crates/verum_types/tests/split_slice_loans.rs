//! Opposite halves share the source lifetime and occupy disjoint storage.
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_types::TypeChecker;

const OPERATIONS: &str = r#"
    fn divide<T>(data: &mut [T], middle: USize) -> (&mut [T], &mut [T]) {
        @intrinsic("slice_split_at_mut", data, middle)
    }
    fn exchange<T>(a: &mut T, b: &mut T) { @intrinsic("swap", a, b) }
    fn checked_divide<T>(data: &mut [T], middle: Int) -> (&mut [T], &mut [T]) {
        assert(middle >= 0);
        divide(data, middle as USize)
    }
"#;

fn diagnostics(source: &str) -> List<Text> {
    let source = format!("{OPERATIONS}\n{source}");
    let module = FastParser::new()
        .parse_module_str(&source, FileId::new(1))
        .unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("split_test");
    let mut errors = checker.prepare_module_declarations(&module);
    checker.with_module_declarations(&module, |checker| {
        for item in &module.items {
            if let Err(error) = checker.check_item(item) {
                errors.push(error);
            }
        }
    });
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| error.to_diagnostic().code().unwrap_or("").into())
        .collect()
}

#[test]
fn disjoint_halves_of_one_selected_split_can_be_used_together() {
    for call in ["divide(data, mid as USize)", "checked_divide(data, mid)"] {
        let errors = diagnostics(&format!(
            "
            fn shuffle<T>(data:&mut [T], mid:Int, i:Int, j:Int) {{
                let (left,right)={call};
                exchange(&mut right[j],&mut left[i]);
            }}"
        ));
        assert!(errors.is_empty(), "{call}: {errors:?}");
    }
}

#[test]
fn the_sibling_fact_does_not_cover_overlaps_or_values_reached_through_elements() {
    for operand in [
        "exchange(&mut left[i], &mut left[j]);",
        "exchange(&mut left[i], &mut data[j]);",
        "let left=right; exchange(&mut left[i], &mut right[j]);",
        "let (other, tail)=checked_divide(data, j); exchange(&mut left[i], &mut tail[j]);",
    ] {
        let errors = diagnostics(&format!(
            "
            fn overlap(data:&mut [Int], mid:Int, i:Int, j:Int) {{
                let (left,right)=checked_divide(data,mid); {operand}
            }}"
        ));
        assert!(errors.iter().any(|e| e == "E310"), "{operand}: {errors:?}");
    }
    let errors = diagnostics(
        "
        fn indirect(data:&mut [&mut Int], mid:Int) {
            let (left,right)=checked_divide(data,mid);
            exchange(&mut *left[0], &mut *right[0]);
        }",
    );
    assert!(errors.iter().any(|e| e == "E310"), "{errors:?}");
}

#[test]
fn an_opaque_or_alternate_tuple_result_cannot_create_a_partition_proof() {
    for body in [
        "(first, second)",
        "if mid == 2 { return (first,second); }; divide(first, mid as USize)",
    ] {
        let errors = diagnostics(&format!(
            "
            fn choose(first:&mut [Int],second:&mut [Int],mid:Int)->(&mut [Int],&mut [Int]) {{
                {body}
            }}
            fn inspect(first:&mut [Int],second:&mut [Int],mid:Int,i:Int) {{
                let (left,right)=choose(first,second,mid);
                exchange(&mut left[i],&mut right[0]);
            }}"
        ));
        assert!(errors.iter().any(|e| e == "E310"), "{body}: {errors:?}");
    }
}

#[test]
fn a_borrowed_half_still_cannot_outlive_its_original_storage() {
    let errors = diagnostics(
        "
        fn escape()->&mut [Int] {
            let mut data:[Int;3]=[3,5,8];
            let (left,right)=checked_divide(&mut data,1);
            right
        }",
    );
    assert!(errors.iter().any(|e| e == "E312"), "{errors:?}");
}

#[test]
fn nested_guards_have_a_bounded_source_proof() {
    let check = |guards: &str| {
        diagnostics(&format!(
            "
        fn guarded(data:&mut [Int], middle:USize)->(&mut [Int], &mut [Int]) {{
            {guards} divide(data,middle)
        }}
        fn use_both(data:&mut [Int], middle:USize, i:Int) {{
            let (left,right)=guarded(data,middle);
            exchange(&mut left[i], &mut right[0]);
        }}"
        ))
    };
    let guarded = format!("assert({}true{});", "(".repeat(24), ")".repeat(24));
    assert!(check(&guarded).is_empty());
    let errors = check(&"true;".repeat(4097));
    assert!(errors.iter().any(|e| e == "E310"), "{errors:?}");
}
