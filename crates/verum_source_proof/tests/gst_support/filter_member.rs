use verum_common::Text;

pub(super) fn theorem() -> Text {
    // Abbreviate only source expressions. Both directions carry evidence,
    // including membership and compatibility of the very same candidate.
    let iff = "(|a:Type| |b:Type| exists f:fn(a)->b. b implies a)";
    let image = |row: &str| {
        format!("(exists p:C. exists m:mem({row},p). exists e:Path<I>(key(p),i). compatible(p))")
    };
    let nil_image = image("nil");
    let xs_image = image("xs");
    let cons_image = image("cons(q,xs)");
    let xs_law = format!("{iff}(imem(wanted(xs),i),{xs_image})");
    let cons_law = format!("{iff}(imem(wanted(cons(q,xs)),i),{cons_image})");

    format!(
        r#"public theorem filter_member(
    C:Type, L:Type, nil:L, cons:fn(C,L)->L,
    lists:fn<pred:meta fn(L)->Type>(pred(nil),fn<x:meta C,xs:meta L>(pred(xs))->pred(cons(x,xs)))->fn<xs:meta L>()->pred(xs),
    I:Type, IL:Type, inil:IL, icons:fn(I,IL)->IL,
    key:fn(C)->I, mem:fn(L,C)->Type, imem:fn(IL,I)->Type,
    void:Type, absurd:fn<t:meta Type>(void)->t,
    empty:fn<p:meta C>(mem(nil,p))->void,
    head:fn<a:meta C,xs:meta L>()->mem(cons(a,xs),a),
    tail:fn<a:meta C,xs:meta L,p:meta C>(mem(xs,p))->mem(cons(a,xs),p),
    split:fn<a:meta C,xs:meta L,p:meta C,t:meta Type>(
        mem(cons(a,xs),p),fn(Path<C>(p,a))->t,fn(mem(xs,p))->t)->t,
    iempty:fn<i:meta I>(imem(inil,i))->void,
    ihead:fn<a:meta I,ys:meta IL>()->imem(icons(a,ys),a),
    itail:fn<a:meta I,ys:meta IL,i:meta I>(imem(ys,i))->imem(icons(a,ys),i),
    isplit:fn<a:meta I,ys:meta IL,i:meta I,t:meta Type>(
        imem(icons(a,ys),i),fn(Path<I>(i,a))->t,fn(imem(ys,i))->t)->t,
    compatible:fn(C)->Type, wanted:fn(L)->IL, initial:Path<IL>(wanted(nil),inil),
    decide:fn<p:meta C,t:meta Type>(fn(compatible(p))->t,fn(fn<z:meta Type>(compatible(p))->z)->t)->t,
    keep:fn<p:meta C,ps:meta L>(compatible(p))->Path<IL>(wanted(cons(p,ps)),icons(key(p),wanted(ps))),
    drop:fn<p:meta C,ps:meta L>(fn<z:meta Type>(compatible(p))->z)->Path<IL>(wanted(cons(p,ps)),wanted(ps))
): forall i:I. forall xs:L. {xs_law}
proof {{
    intro(i);
    have empty_out: imem(wanted(nil),i) implies {nil_image}
        by rewrite(initial), intro(m), exact(absurd({nil_image},iempty(i,m)));
    have empty_in: {nil_image} implies imem(wanted(nil),i)
        by intro(w), exact(absurd(imem(wanted(nil),i),empty(w.0,w.1.0)));
    have extend_row: forall q:C. forall xs:L. {xs_image} implies {cons_image}
        by intro(q,xs,w), exact((w.0,(tail(q,xs,w.0,w.1.0),w.1.1)));
    have found: forall q:C. forall xs:L. compatible(q) implies
        (i == key(q)) implies {cons_image}
        by intro(q,xs,k,e), rewrite(e), exact((q,(head(q,xs),(@builtin_refl(key(q)),k))));
    have hit: forall p:C. forall q:C. forall ys:IL.
        (key(p) == i) implies (p == q) implies imem(icons(key(q),ys),i)
        by intro(p,q,ys,e), rewrite < e, intro(h), rewrite(h), exact(ihead(key(q),ys));
    have transfer: forall p:C. forall q:C. (p == q) implies compatible(p) implies compatible(q)
        by intro(p,q,e), rewrite(e), intro(h), exact(h);
    have clash: forall p:C. forall q:C. forall t:Type. compatible(p) implies
        (forall z:Type. compatible(q) implies z) implies (p == q) implies t
        by intro(p,q,t,k,n,e), exact(n(t,transfer(p,q,e,k)));
    have keep_out: forall q:C. forall xs:L. {xs_law} implies compatible(q) implies
        imem(wanted(cons(q,xs)),i) implies {cons_image}
        by intro(q,xs,ih,k), rewrite(keep(q,xs,k)), intro(m),
            exact(isplit(key(q),wanted(xs),i,{cons_image},m,found(q,xs,k),
                |h:imem(wanted(xs),i)| extend_row(q,xs,ih.0(h))));
    have keep_in: forall q:C. forall xs:L. {xs_law} implies compatible(q) implies
        {cons_image} implies imem(wanted(cons(q,xs)),i)
        by intro(q,xs,ih,k), rewrite(keep(q,xs,k)), intro(w),
            exact(split(q,xs,w.0,imem(icons(key(q),wanted(xs)),i),w.1.0,
                hit(w.0,q,wanted(xs),w.1.1.0),
                |m:mem(xs,w.0)| itail(key(q),wanted(xs),i,ih.1((w.0,(m,w.1.1))))));
    have drop_out: forall q:C. forall xs:L. {xs_law} implies
        (forall z:Type. compatible(q) implies z) implies
        imem(wanted(cons(q,xs)),i) implies {cons_image}
        by intro(q,xs,ih,n), rewrite(drop(q,xs,n)), intro(m), exact(extend_row(q,xs,ih.0(m)));
    have drop_in: forall q:C. forall xs:L. {xs_law} implies
        (forall z:Type. compatible(q) implies z) implies
        {cons_image} implies imem(wanted(cons(q,xs)),i)
        by intro(q,xs,ih,n), rewrite(drop(q,xs,n)), intro(w),
            exact(split(q,xs,w.0,imem(wanted(xs),i),w.1.0,
                clash(w.0,q,imem(wanted(xs),i),w.1.1.1,n),
                |m:mem(xs,w.0)| ih.1((w.0,(m,w.1.1)))));
    have step: forall q:C. forall xs:L. {xs_law} implies {cons_law}
        by intro(q,xs,ih), exact(decide(q,{cons_law},
            |k:compatible(q)| (keep_out(q,xs,ih,k),keep_in(q,xs,ih,k)),
            |n:fn<z:meta Type>(compatible(q))->z| (drop_out(q,xs,ih,n),drop_in(q,xs,ih,n))));
    exact(lists(|xs:L| {xs_law},(empty_out,empty_in),step));
}}"#
    )
    .into()
}
