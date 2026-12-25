//! Raw declarations generated from the selected cvc5 C headers.
//! Safe ownership and precondition checks live in verum_smt.
#![allow(
    non_camel_case_types,
    non_snake_case,
    non_upper_case_globals,
    clippy::all
)]

pub const CVC5_VERSION: &str = "1.5.0";

#[cfg(any(feature = "static", feature = "system"))]
include!(concat!(env!("OUT_DIR"), "/cvc5.rs"));

// Check the generated C declarations, including the signed kind encoding
// used to pass operations to cvc5_mk_term. The loaded version is checked
// independently when the safe adapter creates its session.
#[cfg(any(feature = "static", feature = "system"))]
const _: () = {
    let _: unsafe extern "C" fn() -> bool = cvc5_has_error;
    let _: unsafe extern "C" fn() -> *const std::ffi::c_char = cvc5_get_error_message;
    let _: unsafe extern "C" fn(*mut Cvc5) -> *const std::ffi::c_char = cvc5_get_version;
    let _: unsafe extern "C" fn(
        *mut Cvc5TermManager,
        std::ffi::c_int,
        usize,
        *const Cvc5Term,
    ) -> Cvc5Term = cvc5_mk_term;
    assert!(CVC5_KIND_EQUAL == 2 && CVC5_KIND_ADD == 20 && CVC5_KIND_LAST_KIND == 294);
};
