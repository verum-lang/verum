use super::{consumer_errors_in, errors, produce, publish};
use verum_common::Text;
use verum_types::TypeChecker;

#[test]
fn scoped_borrows_survive_compiled_and_interface_only_publication() {
    let api = r#"module archive.equalities;
        public type Writer is protocol {
            fn send(&mut self, @noescape bytes: &[Byte]) -> Int;
        };
        public type Legacy is protocol {
            fn send(&mut self, bytes: &[Byte]) -> Int;
        };
        public type Buffered is protocol extends Writer {};
        public type Store is protocol {
            fn save(&mut self, @noescape items: &[&Int]);
        };
        public type Slot is { public saved: &Int };
        public fn carried(@noescape s: &Slot) -> &Int { s.saved }
        public fn measure(dst: &mut &[Byte], @noescape temp: &[Byte]) -> Int {
            temp.len()
        }
    "#;
    for interface in [false, true] {
        let module = produce(api, interface);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&wire).unwrap();
        let signature = metadata.functions.get(&Text::from("archive.equalities.measure")).unwrap()
            .source_signature.as_ref().unwrap();
        assert_eq!(verum_ast::source_signature::scoped_borrow_operands(signature).unwrap().as_slice(), &[1]);
        for eager in [false, true] {
            for (ok, source) in [
                (true, "fn go<W:archive.equalities.Writer>(s:&mut W)->Int{let a=[17_u8;2];s.send(&a[..])}"),
                (true, "fn go(s:&mut dyn archive.equalities.Writer)->Int{let a=[17_u8;2];s.send(&a[..])}"),
                (true, "fn go<W:archive.equalities.Buffered>(s:&mut W)->Int{let a=[17_u8;2];s.send(&a[..])}"),
                (true, "fn go(s:&mut &[Byte])->Int{let a=[17_u8;2];archive.equalities.measure(s,&a[..])}"),
                (false,"fn go<W:archive.equalities.Legacy>(s:&mut W)->Int{let a=[17_u8;2];s.send(&a[..])}"),
                (true, "type Count is { public n:Int }; implement archive.equalities.Writer for Count { fn send(&mut self, src:&[Byte])->Int{ self.n+=src.len();self.n } }"),
                (true, "type Count is { public other:&Int, public n:Int }; implement archive.equalities.Writer for Count { fn send(&mut self, src:&[Byte])->Int{self.n+=src.len();self.n} } fn run(s:&mut Count)->Int{let a=[17_u8;2];s.send(&a[..])}"),
                (false,"type Sink is { public saved:&[Byte] }; implement archive.equalities.Writer for Sink { fn send(&mut self, src:&[Byte])->Int{self.saved=src;src.len()} }"),
                (false,"type Sink is { public saved:&[Byte] }; implement Sink { fn send(&mut self,x:&[Byte])->Int{self.saved=x;x.len()} } fn run(s:&mut Sink)->Int{let a=[17_u8;2];s.send(&a[..])}"),
                (true, "type Sink is { public saved:&Int }; implement archive.equalities.Store for Sink { fn save(&mut self, input:&[&Int]){self.saved=input[0];} }"),
                (true, "fn go<S:archive.equalities.Store>(s:&mut S, outer:&Int){let a=[outer];s.save(&a[..]);}"),
                (false,"fn go<S:archive.equalities.Store>(s:&mut S){let inner=19;let a=[&inner];s.save(&a[..]);}"),
                (false,"fn go(s:&mut &[Byte], f:fn(&mut &[Byte],&[Byte])->Int)->Int{let a=[17_u8;2];f(s,&a[..])}"),
                (true, "mount archive.equalities.{Slot,carried}; fn go(outer:&Int)->&Int{let s=Slot{saved:outer};carried(&s)}"),
                (false,"mount archive.equalities.{Slot,carried}; fn go()->&Int{let local=19;let s=Slot{saved:&local};carried(&s)}"),
            ] {
                let result = consumer_errors_in("client.scoped", &metadata, source, eager);
                if ok {
                    assert!(result.is_empty(), "interface={interface} eager={eager}: {source} {result:?}");
                } else {
                    assert!(result.iter().any(|error| error.starts_with("E312")),
                        "interface={interface} eager={eager}: {source} {result:?}");
                }
            }
        }
        let mut previous = bytes.clone();
        previous[6..8].copy_from_slice(&130u16.to_le_bytes());
        let error = verum_vbc::deserialize::deserialize_module_validated(&previous).unwrap_err();
        assert!(error.to_string().contains("scoped parameter borrows require VBC 2.131"), "{error}");
        let mut previous = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
        previous[8..12].copy_from_slice(&38u32.to_le_bytes());
        assert!(verum_types::core_metadata::decode_metadata(&previous).unwrap_err().contains("unsupported metadata schema"));
    }
}

#[test]
fn scoped_borrows_are_checked_at_the_implementation() {
    for source in [
        "fn leak(@noescape x:&[Byte])->&[Byte]{let alias=x;alias}",
        "fn leak(@noescape x:&[Byte])->&Byte{&x[0]}",
        "fn leak(@noescape x:&mut [Byte])->&mut [Byte]{&mut x[1..]}",
        "type Boxed is { public item:&Int }; fn leak(@noescape x:&Int)->Boxed{Boxed{item:x}}",
        "fn store(s:&mut &Int,@noescape x:&Int,f:fn(&mut &Int,&Int)){f(s,x);}",
        "type Slot is { public n:Int, public saved:&Int }; fn store(@noescape s:&mut Slot){s.saved=&s.n;}",
        "type Slot is { public n:Int, public saved:&Int }; fn store(@noescape s:&mut Slot){let alias=&mut *s;alias.saved=&alias.n;}",
        "type Slot is { public n:Int, public saved:&Int }; fn store(@noescape s:&mut Slot){let local=19;s.saved=&local;}",
        "type Slot is {public n:Int,public saved:&Int}; fn forward(@noescape s:&mut Slot,op:fn(&mut Slot)){op(s);}",
        "fn forward(@noescape x:&Int,op:fn(&Int)){op(x);}",
        "type Slot is {public n:Int,public saved:&Int}; fn retain(s:&mut Slot){s.saved=&s.n;} fn forward(@noescape s:&mut Slot){retain(s);}",
        "fn leak(@noescape x:&Int)->fn()->Int{move || *x}",
        "fn invalid(@noescape x:Int)->Int{x}",
        "async fn invalid(@noescape x:&Int)->Int{*x}",
        "unsafe fn invalid(@noescape x:&Int)->Int{*x}",
        "fn invalid(@noescape @noescape x:&Int)->Int{*x}",
        "fn invalid(@noescape(true) x:&Int)->Int{*x}",
        "fn invalid(@noescape x:&Int)->Int;",
    ] {
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        let result = errors(&mut checker, source);
        assert!(result.iter().any(|error| error.starts_with("E312")), "{source} {result:?}");
    }
    for source in [
        "type Slot is {public saved:&Int}; fn read(@noescape s:&Slot)->&Int{s.saved}",
        "type Slot is {public saved:&Int}; fn read(@noescape s:&mut Slot)->&Int{s.saved}",
        "type Slot is {public saved:&Int}; fn store(@noescape s:&mut Slot,outer:&Int){s.saved=outer;}",
        "type Slot is {public saved:&Int}; fn write(@noescape s:&mut Slot,outer:&Int){s.saved=outer;} fn call(@noescape s:&mut Slot,outer:&Int){write(s,outer);}",
        "type Slot is {public saved:&Int}; fn read(@noescape s:&Int)->Int{let tmp=Slot{saved:s};*tmp.saved}",
    ] {
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        let result = errors(&mut checker, source);
        assert!(result.is_empty(), "{source} {result:?}");
    }
}
