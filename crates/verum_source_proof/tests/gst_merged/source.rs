//! Expand repeated formulas as plain source, with no predicate parameters
//! for the intermediate results. The independently constructed judgments
//! check the expansion, including all binders.
use verum_common::Text;

const BOTH: &str = "(|a:Type| |b:Type| exists x:a. b)";
const IFF: &str = "(|a:Type| |b:Type| exists f:fn(a)->b. b implies a)";
const INPUT: &str = r#"C:Type, I:Type, O:Type, key:fn(C)->I,
    candidate:fn(C)->Type, compatible:fn(C)->Type, retained:fn(I)->Type,
    agrees:fn(C)->Type, slot:fn(O,I)->Type,
    unique:fn<p:meta C,q:meta C>(candidate(p),candidate(q),Path<I>(key(p),key(q)))->Path<C>(p,q),
    single:fn<o:meta O,i:meta I,j:meta I>(slot(o,i),slot(o,j))->Path<I>(i,j)"#;
const COVER: &str = r#"(forall p:C. candidate(p) implies (exists o:O. slot(o,key(p)))) implies
    (forall i:I. retained(i) implies (exists o:O. slot(o,i))) implies"#;

const KEPT: &str = "(exists i:I. exists h:slot(o,i). retained(i))";
const SURVIVES: &str =
    "(exists p:C. exists m:candidate(p). exists h:slot(o,key(p)). compatible(p))";
const FULL: &str = "(exists p:C. exists m:candidate(p). exists h:slot(o,key(p)). agrees(p))";
const SOME: &str = "(exists p:C. exists m:candidate(p). compatible(p))";
const ALL: &str = "(forall p:C. candidate(p) implies compatible(p) implies agrees(p))";

fn exact() -> Text {
    format!(
        r#"{BOTH}(
        (forall p:C. candidate(p) implies {IFF}(
            (exists i:I. exists m:retained(i). i == key(p)),compatible(p))),
        (forall i:I. retained(i) implies (exists p:C. exists m:candidate(p). key(p) == i)))"#
    )
    .into()
}

fn correspondence() -> Text {
    format!("(forall o:O. {IFF}({KEPT},{SURVIVES}))").into()
}

fn slot_agreement() -> Text {
    format!("(forall o:O. {SURVIVES} implies {FULL})").into()
}

fn bridge() -> Text {
    let image = correspondence();
    let exact = exact();
    let all = slot_agreement();
    format!(
        r#"{BOTH}({IFF}({image},{exact}),{BOTH}(
        {IFF}((exists o:O. {SURVIVES}),{SOME}),
        {IFF}({all},{ALL})))"#
    )
    .into()
}

pub(super) fn merged() -> Text {
    let exact = exact();
    let global = bridge();
    let rows = correspondence();
    let all = slot_agreement();
    let witness = "(exists q:C. exists m:candidate(q). exists e:Path<I>(key(q),i). compatible(q))";
    let image = format!("(forall i:I. {IFF}(retained(i),{witness}))");
    format!(r#"mount gst.exact.exact_membership;

// A slot may be unlabelled. Only the two actual inputs need coverage.
public theorem merged_iff({INPUT}):
    {COVER}
    {global}
proof {{
    intro(locate,locate_id);
    have by_id: {IFF}({image},{exact})
        by exact(exact_membership(C,I,key,candidate,compatible,retained,unique));
    have align: forall o:O. forall p:C. forall i:I.
        (key(p) == i) implies slot(o,i) implies slot(o,key(p))
        by intro(o,p,i,e), rewrite(e), intro(h), exact(h);
    have into_slot: forall o:O. forall i:I. slot(o,i) implies {witness} implies {SURVIVES}
        by intro(o,i,s,w), exact((w.0,(w.1.0,(align(o,w.0,i,w.1.1.0,s),w.1.1.1))));
    have from_slot: forall o:O. forall i:I. slot(o,i) implies {SURVIVES} implies {witness}
        by intro(o,i,s,w), exact((w.0,(w.1.0,(single(o,key(w.0),i,w.1.1.0,s),w.1.1.1))));
    have pull_id: forall o:O. forall i:I. slot(o,i) implies {KEPT} implies retained(i)
        by intro(o,i,h,k), rewrite < single(o,k.0,i,k.1.0,h), exact(k.1.1);
    have register: {rows} implies forall p:C. candidate(p) implies compatible(p) implies retained(key(p))
        by intro(r,p,m,z), exact(pull_id(locate(p,m).0,key(p),locate(p,m).1,
            r(locate(p,m).0).1((p,(m,(locate(p,m).1,z))))));
    have transfer: {rows} implies forall i:I. {witness} implies retained(i)
        by intro(r,i,w), rewrite < (w.1.1.0), exact(register(r,w.0,w.1.0,w.1.1.1));
    have represented: {rows} implies {image}
        by intro(r,i), exact((
            |h:retained(i)| from_slot(locate_id(i,h).0,i,locate_id(i,h).1,
                r(locate_id(i,h).0).0((i,(locate_id(i,h).1,h)))),
            transfer(r,i)));
    have kept_row: {image} implies forall o:O. {KEPT} implies {SURVIVES}
        by intro(d,o,k), exact(into_slot(o,k.0,k.1.0,d(k.0).0(k.1.1)));
    have saved: {image} implies forall o:O. {SURVIVES} implies {KEPT}
        by intro(d,o,w), exact((key(w.0),(w.1.1.0,
            d(key(w.0)).1((w.0,(w.1.0,(@builtin_refl(key(w.0)),w.1.1.1)))))));
    have placed: {image} implies {rows}
        by intro(d,o), exact((kept_row(d,o),saved(d,o)));
    have slots_to_exact: {rows} implies {exact}
        by intro(r), exact(by_id.0(represented(r)));
    have exact_to_slots: {exact} implies {rows}
        by intro(e), exact(placed(by_id.1(e)));

    have from_owner: (exists o:O. {SURVIVES}) implies {SOME}
        by intro(w), exact((w.1.0,(w.1.1.0,w.1.1.1.1)));
    have to_owner: {SOME} implies (exists o:O. {SURVIVES})
        by intro(w), exact((locate(w.0,w.1.0).0,(w.0,(w.1.0,(locate(w.0,w.1.0).1,w.1.1)))));

    // Full agreement may be witnessed by a different row. It must have
    // the same key and therefore be the requested candidate.
    have identify: forall o:O. forall p:C. candidate(p) implies slot(o,key(p)) implies
        {FULL} implies agrees(p)
        by intro(o,p,m,h,w), rewrite < unique(w.0,p,w.1.0,m,
            single(o,key(w.0),key(p),w.1.1.0,h)), exact(w.1.1.1);
    have unpack: {all} implies {ALL}
        by intro(d,p,m,z), exact(identify(locate(p,m).0,p,m,locate(p,m).1,
            d(locate(p,m).0,(p,(m,(locate(p,m).1,z))))));
    have pack: {ALL} implies {all}
        by intro(d,o,w), exact((w.0,(w.1.0,(w.1.1.0,d(w.0,w.1.0,w.1.1.1)))));
    exact(((slots_to_exact,exact_to_slots),((from_owner,to_owner),(unpack,pack))));
}}"#).into()
}

fn row_formula() -> Text {
    format!(
        r#"{BOTH}({IFF}({KEPT},{SURVIVES}),
        ((active == yes) implies {BOTH}((seen == yes),
            {BOTH}((field_only == no),{BOTH}(
                ((o == anchor) implies {SURVIVES}),({SURVIVES} implies {FULL}))))))"#
    )
    .into()
}

fn policy(exactness: &str, some: &str, agreement: &str) -> Text {
    format!(
        r#"{BOTH}({exactness},{BOTH}(
        ((active == yes) implies {BOTH}((seen == yes),{BOTH}({some},{agreement}))),
        ((field_only == yes) implies active == no)))"#
    )
    .into()
}

pub(super) fn covered() -> Text {
    let exact = exact();
    let rows = correspondence();
    let all = slot_agreement();
    let merged = bridge();
    let row = row_formula();
    let global = format!("(forall o:O. {row})");
    let at = format!("(|o:O| {row})(owner(j,k))");
    let local = format!("(forall j:J. forall k:K(j). {at})");
    let owner_policy = policy(&rows, &format!("(exists o:O. {SURVIVES})"), &all);
    let valid = policy(&exact, SOME, ALL);
    let negative =
        format!("(forall j:J. forall k:K(j). ({at} implies void) implies {valid} implies void)");
    format!(
        r#"mount gst.merged.merged_iff;
mount gst.partition.partition_iff;
mount gst.segmented.segmented_iff;

// Both directions refer to the same anchor across every block. A negative
// witness must refute the actual proposition at the indicated local index.
public theorem covered_iff(
    {INPUT},
    anchor:O, B:Type, yes:B, no:B, void:Type, absurd:fn<t:meta Type>(void)->t,
    clash:fn(Path<B>(no,yes))->void,
    bits:fn<x:meta B,t:meta Type>(fn(Path<B>(x,yes))->t,fn(Path<B>(x,no))->t)->t,
    seen:B, active:B, field_only:B, J:Type, K:fn(J)->Type,
    owner:fn<j:meta J>(K(j))->O
): {COVER}
    ((exists o:O. {KEPT}) implies (|o:O| {KEPT})(anchor)) implies
    (forall o:O. exists j:J. exists k:K(j). owner(j,k) == o) implies
    {BOTH}({IFF}({local},{valid}),{negative})
proof {{
    intro(locate,locate_id,pick,cover);
    have merge: {merged}
        by exact(merged_iff(C,I,O,key,candidate,compatible,retained,agrees,slot,
            unique,single,locate,locate_id));
    have rules: {IFF}({global},{owner_policy})
        by exact(segmented_iff(O,|o:O| {KEPT},|o:O| {SURVIVES},anchor,|o:O| {FULL},
            B,yes,no,void,absurd,clash,bits,seen,active,field_only,pick));
    have split_rows: {IFF}({global},{local})
        by exact(partition_iff(O,J,K,owner,|o:O| {row},cover));
    have to_event: {owner_policy} implies {valid}
        by intro(h), exact((merge.0.0(h.0),(
            |d:Path<B>(active,yes)| (h.1.0(d).0,(
                merge.1.0.0(h.1.0(d).1.0),merge.1.1.0(h.1.0(d).1.1))),
            h.1.1)));
    have to_slots: {valid} implies {owner_policy}
        by intro(h), exact((merge.0.1(h.0),(
            |d:Path<B>(active,yes)| (h.1.0(d).0,(
                merge.1.0.1(h.1.0(d).1.0),merge.1.1.1(h.1.0(d).1.1))),
            h.1.1)));
    have forward: {local} implies {valid}
        by intro(parts), exact(to_event(rules.0(split_rows.1(parts))));
    have backward: {valid} implies {local}
        by intro(event), exact(split_rows.0(rules.1(to_slots(event))));
    have reject: {negative}
        by intro(j,k,deny,event), exact(deny(backward(event,j,k)));
    exact(((forward,backward),reject));
}}"#
    )
    .into()
}

// The predicates below are evaluated at each actual local index. In
// particular the backward proof cannot replace the postcondition with
// an uninterpreted table of verdicts.
pub(super) fn post_iff() -> Text {
    let exact = exact();
    let valid = policy(&exact, SOME, ALL);
    let row = row_formula();
    let kept = format!("(|o:O| {KEPT})(owner(j,k))");
    let survives = format!("(|o:O| {SURVIVES})(owner(j,k))");
    let full = format!("(|o:O| {FULL})(owner(j,k))");
    let at = "forall j:J. forall k:K(j).";
    let live = "sel(present(j,k),sel(sel(seen,no,yes),yes,matched(j,k)),no)";
    let same = format!("sel(kept(j,k),{live},sel({live},no,yes))");
    let branch = |marker: &str| {
        format!(
            r#"sel(
        sel(sel(seen,sel(field_only,no,yes),no),sel(sel({marker},no,yes),yes,{live}),no),
        sel(sel({live},no,yes),yes,full(j,k)),no)"#
        )
    };
    let predicate = |payload: &str| {
        format!("sel(yes,sel(yes,sel({same},sel(sel(active,no,yes),yes,{payload}),no),no),yes)")
    };
    let controls = branch("required(j,k)");
    let idle = branch("no");
    let post = predicate(&controls);
    let test = predicate(&branch("marker"));
    let success = format!("({at} {post} == yes)");
    let args = r#"C,I,O,key,candidate,compatible,retained,agrees,slot,unique,single,anchor,
            B,yes,no,void,absurd,clash,bits,seen,active,field_only,J,K,owner,locate,locate_id,pick,cover"#;
    let table = "fn<j:meta J>(K(j))->B";
    format!(
        r#"mount gst.covered.covered_iff;
mount gst.failure.failed_event;
mount gst.truebit.true_row;

public theorem post_iff(
    {INPUT},
    anchor:O, B:Type, yes:B, no:B, void:Type, absurd:fn<t:meta Type>(void)->t,
    clash:fn(Path<B>(no,yes))->void,
    bits:fn<x:meta B,t:meta Type>(fn(Path<B>(x,yes))->t,fn(Path<B>(x,no))->t)->t,
    seen:B, active:B, field_only:B, J:Type, K:fn(J)->Type,
    owner:fn<j:meta J>(K(j))->O
): {COVER}
    ((exists o:O. {KEPT}) implies (|o:O| {KEPT})(anchor)) implies
    (forall o:O. exists j:J. exists k:K(j). owner(j,k) == o) implies
    forall sel:fn(B,B,B)->B.
    forall on:fn<x:meta B,y:meta B>()->Path<B>(sel(yes,x,y),x).
    forall off:fn<x:meta B,y:meta B>()->Path<B>(sel(no,x,y),y).
    forall kept:{table}. forall present:{table}. forall matched:{table}.
    forall required:{table}. forall full:{table}.
    ({at} (kept(j,k) == yes) implies {kept}) implies
    ({at} {kept} implies kept(j,k) == yes) implies
    ({at} ({live} == yes) implies {survives}) implies
    ({at} {survives} implies {live} == yes) implies
    ({at} (active == yes) implies (owner(j,k) == anchor) implies required(j,k) == yes) implies
    ({at} (active == yes) implies (required(j,k) == yes) implies owner(j,k) == anchor) implies
    ({at} (active == yes) implies {survives} implies (full(j,k) == yes) implies {full}) implies
    ({at} (active == yes) implies {survives} implies {full} implies full(j,k) == yes) implies
    {IFF}({success},{valid})
proof {{
    intro(locate,locate_id,pick,cover,sel,on,off,kept,present,matched,required,full,
        read_k,make_k,read_s,make_s,mark,required_if,compare,full_if);
    have rows: {success} implies {at} (|o:O| {row})(owner(j,k))
        by intro(posts,j,k), exact(true_row(B,yes,no,void,absurd,clash,bits,sel,on,off,
            {kept},{survives},(owner(j,k) == anchor),{full},
            kept(j,k),{live},required(j,k),full(j,k),seen,active,field_only,
            read_k(j,k),make_k(j,k),read_s(j,k),make_s(j,k),mark(j,k),compare(j,k),posts(j,k)));
    have forward: {success} implies {valid}
        by intro(posts), exact(covered_iff({args}).0.0(rows(posts)));

    // If the decision is absent, changing its entire payload cannot
    // change the result. In particular the marker can be set to no.
    have inactive: forall a:B. forall b:B. forall x:B. forall y:B. (a == no) implies
        (sel(yes,sel(yes,sel(b,sel(sel(a,no,yes),yes,x),no),no),yes) == no) implies
        (sel(yes,sel(yes,sel(b,sel(sel(a,no,yes),yes,y),no),no),yes) == no)
        by intro(a,b,x,y,e), rewrite(e), rewrite(off(no,yes)), rewrite(on(yes,x)),
            rewrite(on(yes,y)), intro(h), exact(h);
    have reject: {at} forall marker:B.
        ((marker == yes) implies owner(j,k) == anchor) implies
        ({test} == no) implies {valid} implies void
        by intro(j,k,marker,placed), exact(failed_event({args},j,k,sel,on,off,
            kept(j,k),present(j,k),matched(j,k),marker,full(j,k),
            read_k(j,k),make_k(j,k),read_s(j,k),make_s(j,k),placed,full_if(j,k)));
    have idle: {at} (active == no) implies ({post} == no) implies {valid} implies void
        by intro(j,k,e,h), exact(reject(j,k,no,
            |p:Path<B>(no,yes)| absurd((owner(j,k) == anchor),clash(p)),
            inactive(active,{same},{controls},{idle},e,h)));
    have reject_bit: {at} ({post} == no) implies {valid} implies void
        by intro(j,k,h,g), exact(bits(active,void,
            |d:Path<B>(active,yes)| reject(j,k,required(j,k),required_if(j,k,d),h,g),
            |e:Path<B>(active,no)| idle(j,k,e,h,g)));
    have must: forall b:B. forall p:Type.
        ((b == no) implies p implies void) implies p implies b == yes
        by intro(b,p,deny,g), exact(bits(b,(b == yes),|h:Path<B>(b,yes)| h,
            |h:Path<B>(b,no)| absurd((b == yes),deny(h,g))));
    have backward: {valid} implies {success}
        by intro(g,j,k), exact(must({post},{valid},reject_bit(j,k),g));
    exact((forward,backward));
}}"#
    )
    .into()
}
