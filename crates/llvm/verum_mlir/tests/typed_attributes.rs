use verum_mlir::{
    Context,
    ir::{
        Attribute, Identifier,
        attribute::{ArrayAttribute, BoolAttribute, DictionaryAttribute, StridedLayoutAttribute},
    },
};

#[test]
fn dictionary_checks_names_and_contexts_before_calling_mlir() {
    let ctx = Context::new();
    let other = Context::new();
    let first = Identifier::new(&ctx, "a");
    let last = Identifier::new(&ctx, "z");
    let unit = Attribute::unit(&ctx);
    let flag = Attribute::from(BoolAttribute::new(&ctx, true));
    let dict = DictionaryAttribute::new(&ctx, &[(last, flag), (first, unit)]).unwrap();
    assert_eq!(dict.len(), 2);
    assert_eq!(dict.element(0).unwrap(), (first, unit));
    assert_eq!(dict.element(1).unwrap(), (last, flag));
    assert!(dict.element(usize::MAX).is_err());
    assert_eq!(dict.element_by_name("z"), Some(flag));
    assert_eq!(dict.element_by_name("absent"), None);
    assert!(DictionaryAttribute::new(&ctx, &[]).unwrap().is_empty());
    let round_trip = DictionaryAttribute::try_from(Attribute::from(dict)).unwrap();
    assert_eq!(round_trip.element_by_name("a"), Some(unit));
    assert!(DictionaryAttribute::try_from(flag).is_err());
    assert!(DictionaryAttribute::new(&ctx, &[(first, flag), (last, flag), (first, unit)]).is_err());
    assert!(DictionaryAttribute::new(&ctx, &[(first, Attribute::unit(&other))]).is_err());
    assert!(DictionaryAttribute::new(&ctx, &[(Identifier::new(&other, "a"), unit)]).is_err());
}

#[test]
fn array_bool_and_layout_require_their_own_native_kinds() {
    let ctx = Context::new();
    let boolean = Attribute::parse(&ctx, "true").unwrap();
    let string = Attribute::parse(&ctx, r#""true""#).unwrap();
    assert!(BoolAttribute::try_from(boolean).unwrap().value());
    assert!(BoolAttribute::try_from(string).is_err());
    let array = ArrayAttribute::new(&ctx, &[boolean, string]);
    let array = ArrayAttribute::try_from(Attribute::from(array)).unwrap();
    assert_eq!(array.element(1).unwrap(), string);
    assert!(ArrayAttribute::try_from(Attribute::parse(&ctx, "array<i64: 1>").unwrap()).is_err());
    let layout = StridedLayoutAttribute::new(&ctx, 7, &[24, 6, 1]);
    let layout = StridedLayoutAttribute::try_from(Attribute::from(layout)).unwrap();
    assert_eq!((layout.offset(), layout.stride_count()), (7, 3));
    assert_eq!(layout.stride(1).unwrap(), 6);
    assert!(layout.stride(3).is_err());
    assert!(StridedLayoutAttribute::try_from(boolean).is_err());
}
