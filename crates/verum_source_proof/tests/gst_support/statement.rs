// Common notation for independently reconstructing closed native goals.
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
    ($s:ident; {$builder:ident}) => { $builder(&$s) };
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
