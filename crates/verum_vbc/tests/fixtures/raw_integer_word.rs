#[path = "../support/checked_stdlib.rs"]
mod checked_stdlib;
#[path = "../support/selected_stdlib.rs"]
mod selected_stdlib;

use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{ItemFailurePolicy, VbcCodegen},
};

pub fn module() -> VbcModule {
    let client = Parser::new(include_str!("../../../../core-tests/intrinsics/memory/integer_word_test.vr"))
        .parse_module().unwrap();
    let memory = selected_stdlib::source_unit("intrinsics/memory.vr", "ptr_offset_mut ptr_read ptr_write", 1);
    let mut target = selected_stdlib::source_unit("intrinsics/platform.vr", "target_is_little_endian", 2);
    checked_stdlib::check_pure_declarations(std::slice::from_mut(&mut target));
    let units = [&memory, &target, &client];
    let mut generator = VbcCodegen::new();
    generator.initialize();
    generator.collect_unit_declarations(&units).unwrap();
    generator.resolve_pending_imports();
    generator.compile_unit_items(&units, ItemFailurePolicy::Strict).unwrap();
    generator.finalize_module().unwrap()
}
