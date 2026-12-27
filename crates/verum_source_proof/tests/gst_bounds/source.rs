//! Pointwise rules of Exact.lean's two order checks. Use the candidate
//! key for rows and the identity key for retained IDs.

pub(super) const STRICT_ORDER: &str = r#"public theorem strict_order(
    C:Type, L:Type, nil:L, cons:fn(C,L)->L,
    lists:fn<pred:meta fn(L)->Type>(
        pred(nil),fn<x:meta C,xs:meta L>(pred(xs))->pred(cons(x,xs))
    )->fn<xs:meta L>()->pred(xs),
    I:Type, key:fn(C)->I, next:fn(I)->I, le:fn(I,I)->Type,
    rise:fn<i:meta I>()->le(i,next(i)),
    trans:fn<i:meta I,j:meta I,k:meta I>(le(i,j),le(j,k))->le(i,k),
    ordered:fn(I,L)->Type,
    bound:fn<lo:meta I,a:meta C,xs:meta L>(ordered(lo,cons(a,xs)))->le(lo,key(a)),
    suffix:fn<lo:meta I,a:meta C,xs:meta L>(ordered(lo,cons(a,xs)))->ordered(next(key(a)),xs),
    mem:fn(L,C)->Type, void:Type, absurd:fn<t:meta Type>(void)->t,
    empty:fn<p:meta C>(mem(nil,p))->void,
    split:fn<a:meta C,xs:meta L,p:meta C,t:meta Type>(
        mem(cons(a,xs),p),fn(Path<C>(p,a))->t,fn(mem(xs,p))->t)->t
): (|r:Type| |s:Type| exists h:r. s)(
    (forall a:C. forall xs:L. (exists lo:I. ordered(lo,cons(a,xs))) implies
        (exists lo:I. ordered(lo,xs))),
    (forall a:C. forall xs:L. forall p:C. (exists lo:I. ordered(lo,cons(a,xs))) implies
        mem(xs,p) implies le(next(key(a)),key(p))))
proof {
    have base: forall lo:I. ordered(lo,nil) implies forall p:C. mem(nil,p) implies le(lo,key(p))
        by intro(lo,h,p,m), exact(absurd(le(lo,key(p)),empty(p,m)));
    have head: forall a:C. forall p:C. forall lo:I.
        le(lo,key(a)) implies (p == a) implies le(lo,key(p))
        by intro(a,p,lo,b,e), rewrite(e), exact(b);
    have step: forall a:C. forall xs:L.
        (forall lo:I. ordered(lo,xs) implies forall p:C. mem(xs,p) implies le(lo,key(p))) implies
        forall lo:I. ordered(lo,cons(a,xs)) implies forall p:C. mem(cons(a,xs),p) implies le(lo,key(p))
        by intro(a,xs,ih,lo,h,p,m), exact(split(a,xs,p,le(lo,key(p)),m,
            head(a,p,lo,bound(lo,a,xs,h)),
            |t:mem(xs,p)| trans(lo,key(a),key(p),bound(lo,a,xs,h),
                trans(key(a),next(key(a)),key(p),rise(key(a)),
                    ih(next(key(a)),suffix(lo,a,xs,h),p,t)))));
    have lower: forall xs:L. forall lo:I. ordered(lo,xs) implies
        forall p:C. mem(xs,p) implies le(lo,key(p))
        by exact(lists(|xs:L| forall lo:I. ordered(lo,xs) implies
            forall p:C. mem(xs,p) implies le(lo,key(p)),base,step));
    have rest: forall a:C. forall xs:L. (exists lo:I. ordered(lo,cons(a,xs))) implies
        (exists lo:I. ordered(lo,xs))
        by intro(a,xs,h), exact((next(key(a)),suffix(h.0,a,xs,h.1)));
    have strict: forall a:C. forall xs:L. forall p:C. (exists lo:I. ordered(lo,cons(a,xs))) implies
        mem(xs,p) implies le(next(key(a)),key(p))
        by intro(a,xs,p,h,m), exact(lower(xs,next(key(a)),suffix(h.0,a,xs,h.1),p,m));
    exact((rest,strict));
}"#;

pub(super) const ASYM: &str = r#"public theorem strict_asym(
    I:Type, next:fn(I)->I, le:fn(I,I)->Type,
    rise:fn<i:meta I>()->le(i,next(i)),
    trans:fn<i:meta I,j:meta I,k:meta I>(le(i,j),le(j,k))->le(i,k),
    void:Type, no_back:fn<i:meta I>(le(next(i),i))->void
): forall i:I. forall j:I. le(next(i),j) implies le(next(j),i) implies void
proof {
    intro(i,j,x,y);
    exact(no_back(i,trans(next(i),next(j),i,
        trans(next(i),j,next(j),x,rise(j)),y)));
}"#;
