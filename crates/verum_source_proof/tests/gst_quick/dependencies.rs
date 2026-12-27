//! Independent statements of the imported modules. Reuse the same expected
//! list, order, membership and decision premises as the two composition sites.
use super::*;

fn admissible(s: &mut Scope) {
    bind!(s; void:U, absurd:(pi t:U,n:void; t));
}

fn decisions(s: &mut Scope) {
    bind!(s;
        D:(pi a:U; U),
        pos:(pi a:U,p:a; (D a)), neg:(pi a:U,n:(pi p:a; void); (D a)),
        cases:(pi a:U,t:U,d:(D a),f:(pi p:a; t),g:(pi n:(pi p:a; void); t); t),
    );
}

fn combination() -> Term {
    let mut s = Scope::default();
    admissible(&mut s);
    decisions(&mut s);
    bind!(s; a:U,b:U,x:(D a),y:(D b));
    let out = t!(s; (both (D (both a b)) (D (pi u:a; b))));
    s.close(out, Term::pi)
}

fn row_decisions(guarded: bool) -> Term {
    let mut s = Scope::default();
    candidates(&mut s);
    bind!(s; mem:(pi xs:L,p:C; U));
    admissible(&mut s);
    row_membership(&mut s);
    decisions(&mut s);
    let out = if guarded {
        bind!(s;
            B:U,yes:B,no:B,clash:(pi e:(eq B no yes); void),
            bits:(pi x:B,t:U,f:(pi e:(eq B x yes); t),g:(pi e:(eq B x no); t); t),
            O:U,out:(pi p:C; O),same_out:(pi x:O,y:O; (D (eq O x y))),
            seen:B,active:B,decision:O,field_only:B,ps:L,
            compatible:(pi p:C; U),test:(pi p:C; (D (compatible p))),
        );
        Term::app(s.var("D"), guard(&s))
    } else {
        bind!(s; pred:(pi p:C; U),choose:(pi p:C; (D (pred p))),xs:L);
        t!(s; (both
            (D (sigma p:C,m:(mem xs p); (pred p)))
            (D (pi p:C,m:(mem xs p); (pred p)))))
    };
    s.close(out, Term::pi)
}

fn booleans(symbol: &str) -> Term {
    let mut s = Scope::default();
    bind!(s; B:U,yes:B,no:B);
    admissible(&mut s);
    bind!(s; clash:(pi e:(eq B no yes); void));
    if symbol != "reflect_decision" {
        boolean_ops(&mut s);
    }
    if symbol != "both_true" {
        bind!(s; D:(pi a:U; U));
        read_decision(&mut s);
    }
    let out = match symbol {
        "both_true" => {
            t!(s; (pi x:B,y:B; (iff (eq B (join x y) yes) (both (eq B x yes) (eq B y yes)))))
        }
        "reflect_decision" => t!(s; (pi a:U,d:(D a); (iff (eq B (read a d) yes) a))),
        "decision_rule" => t!(s; (pi a:U,e:U,r:U,h:(iff a e),d:(D a),g:(D r);
            (iff (eq B (join (read a d) (read r g)) yes) (both e r)))),
        _ => unreachable!(),
    };
    s.close(out, Term::pi)
}

fn strict_order() -> Term {
    let mut s = Scope::default();
    candidates(&mut s);
    bind!(s; I:U);
    key_order(&mut s);
    bind!(s; ordered:(pi i:I,xs:L; U));
    order_step(&mut s);
    bind!(s; mem:(pi xs:L,p:C; U));
    admissible(&mut s);
    elimination(&mut s);
    let out = t!(s; (both
        (pi q:C,xs:L,h:(sigma lo:I; (ordered lo (cons q xs))); (sigma lo:I; (ordered lo xs)))
        (pi q:C,xs:L,p:C,h:(sigma lo:I; (ordered lo (cons q xs))),m:(mem xs p);
            (le (next (key q)) (key p)))));
    s.close(out, Term::pi)
}

fn asymmetry() -> Term {
    let mut s = Scope::default();
    bind!(s; I:U);
    successor(&mut s);
    bind!(s; void:U,no_back:(pi i:I,p:(le (next i) i); void));
    let out = t!(s; (pi i:I,j:I,a:(le (next i) j),b:(le (next j) i); void));
    s.close(out, Term::pi)
}

fn elimination(s: &mut Scope) {
    bind!(s;
        empty:(pi p:C,m:(mem nil p); void),
        split:(pi q:C,xs:L,p:C,t:U,m:(mem (cons q xs) p),
            h:(pi e:(eq C p q); t),k:(pi n:(mem xs p); t); t),
    );
}

// The same ordering interface is used once with the candidate key and
// once on identifiers with the identity key. In the latter C denotes I.
fn sorted_rows(symbol: &str) -> Term {
    let mut s = Scope::default();
    candidates(&mut s);
    if symbol == "ordered_extensional" {
        bind!(s; mem:(pi xs:L,p:C; U),sorted:(pi xs:L; U),lt:(pi i:C,j:C; U));
        admissible(&mut s);
        row_membership(&mut s);
        bind!(s;
            rest:(pi q:C,xs:L,h:(sorted (cons q xs)); (sorted xs)),
            strict:(pi q:C,xs:L,p:C,h:(sorted (cons q xs)),m:(mem xs p); (lt q p)),
            asym:(pi i:C,j:C,a:(lt i j),b:(lt j i); void),
        );
        let out = t!(s; (pi xs:L,ys:L,l:(sorted xs),r:(sorted ys),
            f:(pi i:C,m:(mem xs i); (mem ys i)),
            g:(pi i:C,m:(mem ys i); (mem xs i)); (eq L xs ys)));
        return s.close(out, Term::pi);
    }
    bind!(s; I:U,key:(pi p:C; I),mem:(pi xs:L,p:C; U),sorted:(pi xs:L; U),lt:(pi i:I,j:I; U));
    admissible(&mut s);
    elimination(&mut s);
    bind!(s;
        rest:(pi q:C,xs:L,h:(sorted (cons q xs)); (sorted xs)),
        strict:(pi q:C,xs:L,p:C,h:(sorted (cons q xs)),m:(mem xs p); (lt (key q) (key p))),
        asym:(pi i:I,j:I,a:(lt i j),b:(lt j i); void),
        ps:L,l:(sorted ps),
    );
    let out = match symbol {
        "unique_ids" => {
            t!(s; (pi p:C,q:C,m:(mem ps p),n:(mem ps q),e:(eq I (key p) (key q)); (eq C p q)))
        }
        "exact_for_sorted" => {
            bind!(s; compatible:(pi p:C; U),retained:(pi i:I; U));
            t!(s; (iff
                (pi i:I; (iff (retained i)
                    (sigma q:C,m:(mem ps q),e:(eq I (key q) i); (compatible q))))
                (both
                    (pi p:C,m:(mem ps p); (iff (sigma j:I,k:(retained j); (eq I j (key p))) (compatible p)))
                    (pi i:I,k:(retained i); (sigma q:C,m:(mem ps q); (eq I (key q) i)))) ))
        }
        _ => unreachable!(),
    };
    s.close(out, Term::pi)
}

fn filter_member() -> Term {
    let mut s = Scope::default();
    candidates(&mut s);
    bind!(s;
        I:U,IL:U,inil:IL,icons:(pi i:I,ys:IL; IL),key:(pi p:C; I),
    );
    membership(&mut s);
    filter(&mut s);
    let out = t!(s; (pi i:I,xs:L; (iff (imem (wanted xs) i)
        (sigma p:C,m:(mem xs p),e:(eq I (key p) i); (compatible p)))));
    s.close(out, Term::pi)
}

fn increasing() -> Term {
    let mut s = Scope::default();
    lists(&mut s);
    order(&mut s);
    filter(&mut s);
    let out = t!(s; (pi ps:L,lo:I,h:(ordered lo ps); (sorted lo (wanted ps))));
    s.close(out, Term::pi)
}

pub(super) fn expected(symbol: &str) -> Term {
    match symbol {
        "exact_membership" => super::super::exact::statement(false),
        "strict_order" => strict_order(),
        "strict_asym" => asymmetry(),
        "unique_ids" | "exact_for_sorted" | "ordered_extensional" => sorted_rows(symbol),
        "filter_member" => filter_member(),
        "wanted_increasing" => increasing(),
        "both_true" | "reflect_decision" | "decision_rule" => booleans(symbol),
        "combine" => combination(),
        "decide_rows" => row_decisions(false),
        "guard_decision" => row_decisions(true),
        _ => panic!("unreviewed module {symbol}"),
    }
}
