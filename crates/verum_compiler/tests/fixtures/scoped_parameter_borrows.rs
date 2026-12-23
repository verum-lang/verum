use super::{consumer_errors_in, errors, produce, publish};
use verum_common::Text;
use verum_types::TypeChecker;

#[test]
fn applied_static_archive_qualifier_cannot_lend_a_temporary_to_the_result() {
    let api = r#"module archive.equalities;
        public type affine Window<T> is { data: &mut [T], origin: Int };
        implement<T> Window<T> {
            public fn borrow(data: &mut [T], @noescape dims: &[Int],
                             @noescape steps: &[Int], origin: Int) -> Self {
                Window { data, origin }
            }
        }
    "#;
    let imports = "mount archive.equalities.Window; type Row is Window<Int>;";
    for interface in [false, true] {
        let bytes = verum_vbc::serialize::serialize_module(&produce(api, interface)).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&wire).unwrap();
        for eager in [false, true] {
            for owner in ["Window<Int>", "Row", "Window"] {
                // The first case has no temporary arguments at all.
                for arguments in ["dims, steps", "&[1], &[-1]"] {
                    let source = format!(
                        "{imports} fn probe(data:&mut [Int], dims:&[Int], steps:&[Int]) {{
                            let w = {owner}.borrow(data, {arguments}, 0);
                            let _ = w;
                        }}"
                    );
                    let failures = consumer_errors_in("client.scoped", &metadata, &source, eager);
                    assert!(
                        failures.is_empty(),
                        "interface={interface}, eager={eager}: {source}: {failures:?}"
                    );
                }
                // The first operand still supplies a real exclusive loan.
                let data = "let mut data:[Int;1] = [7];";
                let call = format!("{owner}.borrow(&mut data[..], &[1], &[1], 0)");
                let escape = format!("{imports} fn bad() -> Window<Int> {{ {data} {call} }}");
                let conflict = format!(
                    "{imports} fn bad() {{ {data} let w = {call}; data[0] = 8; let _ = w; }}"
                );
                for (code, source) in [("E312", escape), ("E310", conflict)] {
                    let failures = consumer_errors_in("client.scoped", &metadata, &source, eager);
                    assert!(
                        failures.iter().any(|error| error.starts_with(code)),
                        "interface={interface}, eager={eager}: {source}: {failures:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn scoped_returned_record_keeps_its_input_field_after_publication() {
    let api = r#"module archive.equalities;
        public type Holder is { public source: &Int, public number: Int };
        public type Answer is { public value: &Int };
        public pure fn read(@noescape input: &Holder) -> Answer { Answer { value: input.source } }
    "#;
    for interface in [false, true] {
        let module = produce(api, interface);
        let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        let module = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish(&module).unwrap();
        for eager in [false, true] {
            let imports = "mount archive.equalities.{Holder, Answer, read};";
            let safe = format!("{imports} fn make(owner: Holder) -> fn() -> Answer {{ move || read(&owner) }}");
            let accepted = consumer_errors_in("client.scoped", &metadata, &safe, eager);
            assert!(accepted.is_empty(), "interface={interface}, eager={eager}: {accepted:?}");
            for invalid in [
                "fn bad() -> Answer { let n = 3; let item = Holder { source: &n, number: 1 }; read(&item) }",
                "fn bad() -> fn() -> Answer { let n = 3; let item = Holder { source: &n, number: 1 }; move || read(&item) }",
                "fn bad(owner: Holder) -> fn() -> Answer { move || Answer { value: &owner.number } }",
                "fn bad(external: &Int, use_external: Bool) -> fn() -> Answer { let n = 3; let chosen = if use_external { external } else { &n }; let item = Holder { source: chosen, number: 1 }; move || read(&item) }",
            ] {
                let rejected = consumer_errors_in("client.scoped", &metadata, &format!("{imports} {invalid}"), eager);
                assert!(rejected.iter().any(|error| error.starts_with("E312")),
                    "interface={interface}, eager={eager}: {invalid}: {rejected:?}");
            }
        }
    }
}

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
        assert_eq!(verum_ast::source_signature::scoped_borrow_operands(signature).unwrap().arguments.as_slice(), &[1]);
        // `carried` emits `payload_only_inputs` (VBC 2.150+), so check VBC 2.131
        // scoped-borrow compatibility on a fixture without `payload_only_inputs`.
        let scoped_only_api = r#"module archive.equalities;
            public fn measure(dst: &mut &[Byte], @noescape temp: &[Byte]) -> Int {
                temp.len()
            }
        "#;
        let scoped_only_bytes = verum_vbc::serialize::serialize_module(&produce(scoped_only_api, interface)).unwrap();
        let mut named_only = scoped_only_bytes.clone();
        named_only[6..8].copy_from_slice(&verum_vbc::format::SCOPED_BORROWS_VERSION.to_le_bytes());
        assert!(verum_vbc::deserialize::deserialize_module_validated(&named_only).is_ok());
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
        let mut previous = scoped_only_bytes.clone();
        previous[6..8].copy_from_slice(&130u16.to_le_bytes());
        let error = verum_vbc::deserialize::deserialize_module_validated(&previous).unwrap_err();
        assert!(error.to_string().contains("scoped parameter borrows require VBC 2.131"), "{error}");
        let mut pre_payload = bytes.clone();
        pre_payload[6..8].copy_from_slice(&verum_vbc::format::SCOPED_BORROWS_VERSION.to_le_bytes());
        assert!(verum_vbc::deserialize::deserialize_module_validated(&pre_payload).is_err());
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

#[test]
fn scoped_receiver_checks_survive_archive_dispatch_and_writes() {
    let api = r#"module archive.equalities;
        public type Writer is protocol {
            fn send(@noescape &mut self, @noescape bytes:&[Byte])->Int;
            fn flush(@noescape &mut self);
        };
        public type Stream is protocol extends Writer {};
        public type Other is protocol { fn flush(&mut self); };
        public type Peek is protocol { fn get(@noescape &self)->&Int; };
    "#;
    for interface in [false, true] {
        let bytes = verum_vbc::serialize::serialize_module(&produce(api, interface)).unwrap();
        let module = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&module).unwrap();
        let mut older = bytes.clone();
        older[6..8].copy_from_slice(&131u16.to_le_bytes());
        let error = verum_vbc::deserialize::deserialize_module_validated(&older).unwrap_err();
        assert!(error.to_string().contains("scoped receiver borrows require VBC 2.132"), "{error}");
        let mut older = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
        older[8..12].copy_from_slice(&39u32.to_le_bytes());
        assert!(verum_types::core_metadata::decode_metadata(&older).is_err());
        for eager in [true, false] {
            for (ok, source) in [
                (true,"fn take<W:archive.equalities.Writer>(mut w:W)->W{w.flush();w}"),
                (true,"fn take<W:archive.equalities.Stream>(mut w:W)->W{let b=[17_u8;2];w.send(&b[..]);w}"),
                (true, "type Wrap<W:archive.equalities.Writer> is {public inner:W}; implement<W:archive.equalities.Writer> archive.equalities.Writer for Wrap<W>{fn flush(&mut self){self.inner.flush();} fn send(&mut self,b:&[Byte])->Int{self.inner.send(b)}} fn take<W:archive.equalities.Writer>(mut w:Wrap<W>)->Wrap<W>{w.flush();w}"),
                (true, "fn take<P:archive.equalities.Peek>(s:&P)->&Int{s.get()}"),
                (true, "fn take(s:&dyn archive.equalities.Peek)->&Int{s.get()}"),
                (true, "type Saved is {public value:&Int}; implement archive.equalities.Peek for Saved {fn get(&self)->&Int{self.value}} fn take(a:&Int)->&Int{let s=Saved{value:a};s.get()}"),
                (false,"type Saved is {public value:&Int}; implement archive.equalities.Peek for Saved {fn get(&self)->&Int{self.value}} fn take(a:&Int)->&Int{let n=7;let s=Saved{value:&n};s.get()}"),
                (false,"type Saved is {public n:Int}; implement archive.equalities.Peek for Saved {fn get(&self)->&Int{&self.n}}"),
                (false,"fn take<W:archive.equalities.Other>(mut w:W)->W{w.flush();w}"),
                (false,"type Bad is {public n:Int,public saved:&Int}; implement archive.equalities.Writer for Bad { fn send(&mut self,b:&[Byte])->Int{0} fn flush(&mut self){self.saved=&self.n;} }"),
                (false,"type Bad is {public saved:&Int}; implement archive.equalities.Writer for Bad { fn send(&mut self,b:&[Byte])->Int{0} fn flush(&mut self){let n=7;self.saved=&n;} }"),
                (true,"type Pair is {public a:&Int,public b:&Int}; implement archive.equalities.Writer for Pair {fn send(&mut self,b:&[Byte])->Int{b.len()} fn flush(&mut self){let old=self.a;self.a=self.b;self.b=old;}} fn go(a:&Int,b:&Int)->&Int{let mut p=Pair{a:a,b:b};p.flush();p.a}"),
                (false,"type Pair is {public a:&Int,public b:&Int}; implement archive.equalities.Writer for Pair {fn send(&mut self,b:&[Byte])->Int{b.len()} fn flush(&mut self){let old=self.a;self.a=self.b;self.b=old;}} fn go(a:&Int,c:Bool)->&Int{let n=7;let mut p=Pair{a:a,b:&n};if c{p.flush();}p.a}"),
            ] {
                let diagnostics = consumer_errors_in("client.scoped", &metadata, source, eager);
                if ok { assert!(diagnostics.is_empty(), "{source} {diagnostics:?}"); }
                else { assert!(diagnostics.iter().any(|error| error.starts_with("E312")), "{source} {diagnostics:?}"); }
            }
        }
    }
}

#[test]
fn lending_an_affine_guard_requires_its_owner_to_stay_live() {
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    let owner = "core.base.protocols";
    let api = r#"module core.base.protocols;
        public type Deref is protocol { type Target; fn deref(&self) -> &Self.Target; };
        public type Drop is protocol { fn drop(&mut self); };
        public type affine Guard is { public value: &Int };
        implement Deref for Guard {
            type Target = Int;
            fn deref(&self) -> &Int { self.value }
        }
        implement Drop for Guard { fn drop(&mut self) {} }
        public type Ordinary is { public value: &Int };
        implement Ordinary { public fn get(@noescape &self) -> &Int { self.value } }
    "#;
    let valid = r#"
        fn read(g: &Guard) -> Int { *g.deref() }
        fn copy_reference(value: &Int) -> &Int {
            let result: &Int = { let item = Ordinary { value: value }; item.get() };
            result
        }
    "#;
    for interface in [false, true] {
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_current_module_path(owner);
        let diagnostics = errors(&mut checker, api);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let mut ast = super::parse(api);
        checker.commit_resolved_call_targets(&mut ast);
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new(owner));
        let produced = if interface {
            compiler.collect_declaration_interface(&[&ast])
        } else {
            compiler.compile_module(&ast)
        }.unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&produced).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = super::publish_in(owner, &wire).unwrap();
        for eager in [false, true] {
            let imports = "mount core.base.protocols.{Guard, Deref, Ordinary};";
            let accepted = consumer_errors_in(owner, &metadata, &format!("{imports} {valid}"), eager);
            assert!(accepted.is_empty(), "{accepted:?}");
            for body in [
                "let r: &Int = { let g = Guard { value: n }; g.deref() }; r",
                "let r: &Int; { let g = Guard { value: n }; r = g.deref(); } r",
            ] {
                let source = format!("{imports} fn leak(n: &Int) -> &Int {{ {body} }}");
                let errors = consumer_errors_in(owner, &metadata, &source, eager);
                assert!(errors.iter().any(|error| error.starts_with("E312")),
                    "interface={interface}, eager={eager}, {body}: {errors:?}");
            }
        }
    }
}
