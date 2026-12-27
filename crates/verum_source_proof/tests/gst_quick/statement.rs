//! Independent closed statements. Only the two Boolean switches are inputs.
//! Never copy a prefix, domain or result from an elaborator report.
use verum_common::List;
use verum_proof::proof_checker::Term;

#[derive(Default)]
struct Scope {
    names: List<&'static str>,
    domains: List<Term>,
    quick: bool,
    negative: bool,
}

impl Scope {
    fn inner(&self) -> Self {
        Self {
            names: self.names.clone(),
            domains: List::new(),
            quick: self.quick,
            negative: self.negative,
        }
    }

    fn var(&self, name: &str) -> Term {
        Term::var(
            self.names
                .iter()
                .rev()
                .position(|s| *s == name)
                .unwrap_or_else(|| panic!("unbound name in independent goal: {name}")),
        )
    }

    fn close(self, body: Term, binder: fn(Term, Term) -> Term) -> Term {
        self.domains
            .into_iter()
            .rev()
            .fold(body, |b, d| binder(d, b))
    }
}

// A small named notation for Term constructors keeps the 70 domains
// readable and isolates de Bruijn arithmetic in Scope::var. Every
// subexpression is built in the scope of its preceding binders.
macro_rules! bind {
    ($s:ident; $($name:ident:$domain:tt),+ $(,)?) => {{
        $(
            let ty = t!($s; $domain);
            $s.names.push(stringify!($name));
            $s.domains.push(ty);
        )+
    }};
}

macro_rules! t {
    ($s:ident; U) => { Term::universe(0) };
    ($s:ident; $name:ident) => { $s.var(stringify!($name)) };
    ($s:ident; ($binder:ident $($x:ident:$dom:tt),+ ; $body:tt)) => {{
        let mut child = $s.inner();
        bind!(child; $($x:$dom),+);
        let body = t!(child; $body);
        child.close(body, Term::$binder)
    }};
    ($s:ident; (eq $ty:tt $x:tt $y:tt)) => {
        Term::id_ty(t!($s; $ty), t!($s; $x), t!($s; $y))
    };
    ($s:ident; (both $x:tt $y:tt)) => {
        t!($s; ((lam a:U,b:U; (sigma witness:a; b)) $x $y))
    };
    ($s:ident; (iff $x:tt $y:tt)) => {
        t!($s; ((lam a:U,b:U; (sigma f:(pi x:a; b); (pi y:b; a))) $x $y))
    };
    ($s:ident; (holds $p:tt)) => {
        if $s.quick { t!($s; (eq B $p yes)) } else { t!($s; $p) }
    };
    ($s:ident; (fits $p:tt)) => {
        if $s.quick {
            t!($s; (pi observed:(eq B seen yes);
                (eq V (project positions (out $p)) (project positions observation))))
        } else {
            t!($s; (compatible $p))
        }
    };
    ($s:ident; (control $original:tt $mutant:tt)) => {
        if $s.negative { t!($s; $mutant) } else { t!($s; $original) }
    };
    ($s:ident; ($f:tt $($arg:tt)+)) => {{
        let head = t!($s; $f);
        $(let head = Term::app(head, t!($s; $arg));)+
        head
    }};
}

fn candidates(s: &mut Scope) {
    bind!(s;
        C:U, L:U, nil:L, cons:(pi x:C,xs:L; L),
        lists:(pi pred:(pi xs:L; U), base:(pred nil),
            step:(pi p:C,xs:L,ih:(pred xs); (pred (cons p xs))), xs:L; (pred xs)),
    );
}
fn lists(s: &mut Scope) {
    candidates(s);
    bind!(s;
        I:U, IL:U, inil:IL, icons:(pi i:I,ys:IL; IL),
        ilists:(pi pred:(pi ys:IL; U), base:(pred inil),
            step:(pi i:I,ys:IL,ih:(pred ys); (pred (icons i ys))), ys:IL; (pred ys)),
    );
    if s.quick {
        bind!(s; B:U, D:(pi a:U; U), O:U, V:U);
    }
}

fn successor(s: &mut Scope) {
    bind!(s;
        next:(pi i:I; I), le:(pi i:I,j:I; U),
        rise:(pi i:I; (le i (next i))),
        trans:(pi i:I,j:I,k:I,m:(le i j),n:(le j k); (le i k)),
    );
}
fn key_order(s: &mut Scope) {
    bind!(s; key:(pi p:C; I));
    successor(s);
}
fn boolean_ops(s: &mut Scope) {
    bind!(s;
            bits:(pi x:B,t:U,f:(pi e:(eq B x yes); t),g:(pi e:(eq B x no); t); t),
            join:(pi x:B,y:B; B),
            on:(pi y:B; (eq B (join yes y) y)),
            off:(pi y:B; (eq B (join no y) no)),
    );
}
fn order_step(s: &mut Scope) {
    bind!(s;
        bound:(pi lo:I,p:C,xs:L,h:(holds (ordered lo (cons p xs))); (le lo (key p))),
        suffix:(pi lo:I,p:C,xs:L,h:(holds (ordered lo (cons p xs))); (holds (ordered (next (key p)) xs))),
    );
}
fn order(s: &mut Scope) {
    key_order(s);
    if s.quick {
        bind!(s; yes:B, no:B, void:U, absurd:(pi t:U,n:void; t), clash:(pi e:(eq B no yes); void));
        boolean_ops(s);
        bind!(s; ordered:(pi i:I,xs:L; B), sorted:(pi i:I,ys:IL; B),
        );
    } else {
        bind!(s; ordered:(pi i:I,xs:L; U), sorted:(pi i:I,ys:IL; U));
    }
    order_step(s);
    bind!(s;
        id_base:(pi lo:I; (holds (sorted lo inil))),
        front:(pi lo:I,i:I,ys:IL,h:(holds (sorted lo (icons i ys))); (le lo i)),
        rest:(pi lo:I,i:I,ys:IL,h:(holds (sorted lo (icons i ys))); (holds (sorted (next i) ys))),
        build:(pi lo:I,i:I,ys:IL,e:(le lo i),h:(holds (sorted (next i) ys)); (holds (sorted lo (icons i ys)))),
    );
}

fn row_membership(s: &mut Scope) {
    bind!(s;
        empty:(pi p:C,m:(mem nil p); void),
        head:(pi q:C,xs:L; (mem (cons q xs) q)),
        tail:(pi q:C,xs:L,p:C,m:(mem xs p); (mem (cons q xs) p)),
        split:(pi q:C,xs:L,p:C,t:U,m:(mem (cons q xs) p),
            h:(pi e:(eq C p q); t),k:(pi n:(mem xs p); t); t),
    );
}
fn membership(s: &mut Scope) {
    bind!(s; mem:(pi xs:L,p:C; U), imem:(pi ys:IL,i:I; U));
    if !s.quick {
        bind!(s; void:U, absurd:(pi t:U,n:void; t));
    }
    row_membership(s);
    bind!(s;
        iempty:(pi i:I,m:(imem inil i); void),
        ihead:(pi j:I,ys:IL; (imem (icons j ys) j)),
        itail:(pi j:I,ys:IL,i:I,m:(imem ys i); (imem (icons j ys) i)),
        isplit:(pi j:I,ys:IL,i:I,t:U,m:(imem (icons j ys) i),
            h:(pi e:(eq I i j); t),k:(pi n:(imem ys i); t); t),
    );
}

fn read_decision(s: &mut Scope) {
    bind!(s;
        read:(pi a:U,d:(D a); B),
        branch:(pi a:U,d:(D a),t:U,
            f:(pi proof:a,e:(eq B (read a d) yes); t),
            g:(pi refutation:(pi proof:a; void),e:(eq B (read a d) no); t); t),
    );
}
fn event(s: &mut Scope) {
    read_decision(s);
    bind!(s;
        pos:(pi a:U,p:a; (D a)), neg:(pi a:U,n:(pi p:a; void); (D a)),
        same_ids:(pi xs:IL,ys:IL; (D (eq IL xs ys))),
        out:(pi p:C; O), same_out:(pi x:O,y:O; (D (eq O x y))),
        project:(pi ix:IL,x:O; V), same_proj:(pi x:V,y:V; (D (eq V x y))),
        positions:IL, seen:B, observation:O, active:B, decision:O, field_only:B,
    );
}

fn filter(s: &mut Scope) {
    if s.quick {
        event(s);
    } else {
        bind!(s; compatible:(pi p:C; U));
    }
    bind!(s; wanted:(pi xs:L; IL), initial:(eq IL (wanted nil) inil));
    if !s.quick {
        bind!(s; decide:(pi p:C,t:U,h:(pi fit:(fits p); t),
            k:(pi n:(pi z:U,fit:(fits p); z); t); t));
    }
    bind!(s;
        keep:(pi p:C,xs:L,f:(fits p); (eq IL (wanted (cons p xs)) (icons (key p) (wanted xs)))),
        drop:(pi p:C,xs:L,n:(pi z:U,f:(fits p); z); (eq IL (wanted (cons p xs)) (wanted xs))),
    );
}

fn exact(s: &Scope) -> Term {
    // The check_exact substitution changes only the provenance of an ID:
    // its witness would have to be a member of the empty candidate list.
    let origin = if s.quick {
        t!(s; (pi i:I,k:(imem ids i); (sigma q:C,m:(mem ps q); (eq I (key q) i))))
    } else {
        t!(s; (pi i:I,k:(imem ids i); (sigma q:C,m:(mem (control ps nil) q); (eq I (key q) i))))
    };
    let rows = t!(s; (pi p:C,m:(mem ps p);
        (iff (sigma j:I,k:(imem ids j); (eq I j (key p))) (fits p))));
    product(rows, origin)
}

fn product(left: Term, right: Term) -> Term {
    let s = Scope::default();
    Term::app(Term::app(t!(s; (lam a:U,b:U; (sigma h:a; b))), left), right)
}

fn guard(s: &Scope) -> Term {
    // The quick_iff substitution reverses the field-only policy, leaving
    // observation, existence and agreement completely unchanged.
    t!(s; (both
        (pi chosen:(eq B active yes);
            (both (eq B seen yes)
                (both (sigma p:C,m:(mem ps p); (fits p))
                    (pi p:C,m:(mem ps p),fit:(fits p); (eq O (out p) decision)))))
        (pi field:(eq B field_only yes); (eq B active (control no yes)))))
}

fn quick(s: &Scope) -> Term {
    let assertion = t!(s; (lam a:U,e:U,r:U; (sigma d0:(D a),g0:(D r);
        (pi d:(D a),g:(D r);
            (iff (eq B (join (read a d) (read r g)) yes) (both e r))))));
    let equal = t!(s; (eq IL (wanted ps) ids));
    Term::app(Term::app(Term::app(assertion, equal), exact(s)), guard(s))
}

pub(super) fn statement(quick_goal: bool, negative: bool) -> Term {
    let mut s = Scope {
        quick: quick_goal,
        negative,
        ..Scope::default()
    };
    lists(&mut s);
    order(&mut s);
    membership(&mut s);
    bind!(s; no_back:(pi i:I,p:(le (next i) i); void));
    filter(&mut s);
    bind!(s;
        lo:I, ps:L, ids:IL,
    );
    if s.quick {
        bind!(s; canonical:(eq B (join (ordered lo ps) (sorted lo ids)) yes));
    } else {
        bind!(s; l:(ordered lo ps), r:(sorted lo ids));
    }
    let result = if quick_goal {
        quick(&s)
    } else {
        let iff = t!(s; (lam a:U,b:U; (sigma f:(pi x:a; b); (pi y:b; a))));
        Term::app(Term::app(iff, t!(s; (eq IL (wanted ps) ids))), exact(&s))
    };
    s.close(result, Term::pi)
}

#[path = "dependencies.rs"]
mod dependencies;

pub(super) fn expected(symbol: &str) -> Term {
    match symbol {
        "check_exact" | "quick_iff" => statement(symbol == "quick_iff", false),
        _ => dependencies::expected(symbol),
    }
}
