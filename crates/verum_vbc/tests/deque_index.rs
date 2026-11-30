#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn moving_both_backing_spans_preserves_each_live_owner() {
    let source = include_str!("fixtures/deque_resize.vr");
    let module = joined_task::module_from_units(include_str!("fixtures/deque_resize.symbols"), "collections/deque.vr", source, &[]);
    joined_task::check_both_images(module, "core.collections.deque.main", 73);
}

#[test]
fn reads_and_writes_follow_the_logical_head_of_a_wrapped_ring() {
    let probe = r#"
fn probe_index() -> Int {
    let mut ring: Deque<Int> = Deque.with_capacity(2);
    ring.push_back(11);
    ring.push_back(22);
    if !(ring.pop_front() is Maybe.Some(11)) { return -1; }
    ring.push_back(33);
    if ring[0] != 22 || ring[1] != 33 { return -2; }
    ring[0] = 41;
    if !(ring.pop_front() is Maybe.Some(41)) || ring[0] != 33 { return -3; }
    73
}
"#;
    let module = joined_task::module_with_rosters(
        "collections/deque.vr", probe, &["deque_operations.symbols"],
    );
    joined_task::check_both_images(module, "core.collections.deque.probe_index", 73);
}

#[test]
fn ordered_comparisons_borrow_the_original_adjacent_elements() {
    let probe = r#"
type affine OwnedKey is { major: Int, minor: Int };
implement Drop for OwnedKey { fn drop(&mut self) {} }

fn by_major(left: &OwnedKey, right: &OwnedKey) -> Ordering {
    left.major.cmp(&right.major)
}
fn minor_key(item: &OwnedKey) -> Int { item.minor }
type affine Rank is { order: Int, noise: Int };
implement Drop for Rank { fn drop(&mut self) {} }
implement PartialEq for Rank {
    fn eq(&self, other: &Rank) -> Bool { self.order == other.order }
}
implement Eq for Rank {}
implement Ord for Rank {
    fn cmp(&self, other: &Rank) -> Ordering { self.order.cmp(&other.order) }
}
static mut VISITS: Int = 0;
fn rank(item: &OwnedKey) -> Rank {
    unsafe { VISITS += 1; }
    Rank { order:item.major, noise:item.minor }
}

fn probe_sorted() -> Int {
    let mut ints: Deque<Int> = Deque.with_capacity(2);
    if !ints.is_sorted() { return 1; }
    ints.push_back(9);
    if !ints.is_sorted() { return 2; }
    ints.push_back(9);
    if !ints.is_sorted() { return 3; }
    ints.pop_front();
    ints.push_back(7);
    if ints.is_sorted() { return 4; }
    let mut keys: Deque<OwnedKey> = Deque.with_capacity(2);
    if !keys.is_sorted_by(by_major) || !keys.is_sorted_by_key(minor_key) { return 5; }
    keys.push_back(OwnedKey { major: 2, minor: 3 });
    keys.push_back(OwnedKey { major: 1, minor: 4 });
    if keys.is_sorted_by(by_major) || !keys.is_sorted_by_key(minor_key) { return 6; }
    keys.pop_front();
    keys.push_back(OwnedKey { major: 1, minor: 0 });
    if !keys.is_sorted_by(by_major) || keys.is_sorted_by_key(minor_key) { return 7; }
    if keys.index(0).minor != 4 || keys.index(1).minor != 0 { return 8; }
    let mut search: Deque<OwnedKey> = Deque.with_capacity(4);
    if !(search.binary_search_by_key(&Rank {order:3,noise:0}, rank) is Result.Err(0))
        || unsafe { VISITS != 0 } { return 9; }
    search.push_back(OwnedKey {major:0,minor:99});
    search.pop_front();
    for i in range(1,5) { search.push_back(OwnedKey {major:2*i,minor:i}); }
    if !(search.binary_search_by_key(&Rank {order:6,noise:90}, rank) is Result.Ok(2))
        || unsafe { VISITS != 1 } { return 10; }
    if !(search.binary_search_by_key(&Rank {order:0,noise:2}, rank) is Result.Err(0))
        || !(search.binary_search_by_key(&Rank {order:5,noise:3}, rank) is Result.Err(2))
        || !(search.binary_search_by_key(&Rank {order:9,noise:4}, rank) is Result.Err(4)) { return 11; }
    let mut left: Deque<Rank> = Deque.new();
    let mut right: Deque<Rank> = Deque.new();
    left.push_back(Rank { order:1, noise:9 });
    right.push_back(Rank { order:1, noise:3 });
    if !(left.cmp(&right) is Ordering.Equal) { return 12; }
    left.push_back(Rank { order:3, noise:8 });
    if !(right.cmp(&left) is Ordering.Less) { return 13; }
    right.push_back(Rank { order:2, noise:17 });
    if !(left.cmp(&right) is Ordering.Greater) { return 14; }
    73
}
"#;
    let module = joined_task::module_with_rosters(
        "collections/deque.vr", probe, &["deque_operations.symbols"],
    );
    joined_task::check_both_images(module, "core.collections.deque.probe_sorted", 73);
}

#[test]
fn extraction_preserves_affine_elements_across_wraparound_and_predicate_failure() {
    let probe = r#"
static mut RELEASED: Int = 0;
static mut VISITED: Int = 0;
type affine Element is { id: Int };
implement Drop for Element {
    fn drop(&mut self) { unsafe { RELEASED += 1 << (2 * self.id); } }
}
fn fail_on_three(item: &Element) -> Bool {
    unsafe { VISITED = VISITED * 10 + item.id; }
    if item.id == 3 { throw 37; }
    item.id == 2
}
fn evens(item: &Element) -> Bool {
    unsafe { VISITED = VISITED * 10 + item.id; }
    item.id % 2 == 0
}

fn probe_extraction() -> Int {
    {
        let mut ring: Deque<Element> = Deque.with_capacity(4);
        if ring.extract_if(evens).len() != 0 { return 1; }
        ring.push_back(Element { id: 0 });
        ring.pop_front();
        unsafe { RELEASED = 0; }
        for i in range(1, 5) { ring.push_back(Element { id: i }); }
        let code = try { ring.extract_if(fail_on_three); 0 } recover |code| { code };
        if code != 37 || unsafe { VISITED != 123 || RELEASED != 0 } { return 2; }
        if ring.len() != 4 || ring.index(0).id != 1 || ring.index(1).id != 2
            || ring.index(2).id != 3 || ring.index(3).id != 4 { return 3; }
        unsafe { VISITED = 0; }
        let removed = ring.extract_if(evens);
        if unsafe { VISITED != 1234 || RELEASED != 0 } { return 4; }
        if removed.len() != 2 || removed.index(0).id != 2 || removed.index(1).id != 4
            || ring.len() != 2 || ring.index(0).id != 1 || ring.index(1).id != 3 { return 5; }
        if ring.extract_if(evens).len() != 0 { return 6; }
        let rest = ring.extract_if(|item| true);
        if !ring.is_empty() || rest.len() != 2 || rest.index(0).id != 1
            || rest.index(1).id != 3 { return 7; }
    }
    if unsafe { RELEASED != 340 } { return 8; }
    73
}
"#;
    let module = joined_task::module_with_rosters(
        "collections/deque.vr", probe, &["deque_operations.symbols"],
    );
    joined_task::check_both_images(module, "core.collections.deque.probe_extraction", 73);
}

#[test]
fn cloned_values_can_keep_element_storage_and_its_stored_references() {
    let probe = r#"
type Entry is { source: &Int, selected: &Int, marker: Int };
implement Clone for Entry {
    fn clone(&self) -> Self {
        Entry { source: self.source, selected: &self.marker, marker: 0 }
    }
}
fn probe_cloned_slots() -> Int {
    let first = 19;
    let second = 31;
    let mut queue: Deque<Entry> = Deque.with_capacity(2);
    queue.push_back(Entry { source: &first, selected: &second, marker: -1 });
    queue.pop_front();
    queue.push_back(Entry { source: &first, selected: &second, marker: 41 });
    queue.push_back(Entry { source: &second, selected: &first, marker: 73 });
    let copied = queue.to_list();
    if copied.len() != 2 { return 1; }
    let a = copied.index(0);
    let b = copied.index(1);
    if *a.source != first || *b.source != second { return 2; }
    if *a.selected != 41 || *b.selected != 73 || a.marker != 0 || b.marker != 0 { return 3; }
    let suffix = queue.range(1, Int.MAX);
    if suffix.len() != 1 || *suffix.index(0).selected != 73
        || *suffix.index(0).source != second { return 4; }
    let prefix = queue.range(Int.MIN, 1);
    if prefix.len() != 1 || *prefix.index(0).selected != 41
        || *prefix.index(0).source != first { return 5; }
    if queue.range(Int.MAX, Int.MIN).len() != 0 || queue.range(1,1).len() != 0 { return 6; }
    let original: List<Entry> = [
        Entry { source: &second, selected: &first, marker: 47 },
        Entry { source: &first, selected: &second, marker: 61 },
    ];
    let rebuilt: Deque<Entry> = Deque.from_list(&original);
    if rebuilt.len() != 2 || *rebuilt.index(0).selected != 47
        || *rebuilt.index(1).selected != 61 { return 7; }
    if *rebuilt.index(0).source != second || *rebuilt.index(1).source != first
        || rebuilt.index(1).marker != 0 || original.index(1).marker != 61 { return 8; }
    73
}
"#;
    let module = joined_task::module_with_rosters(
        "collections/deque.vr", probe, &["deque_operations.symbols"],
    );
    joined_task::check_both_images(module, "core.collections.deque.probe_cloned_slots", 73);
}

#[test]
fn resizing_and_inserting_separators_clone_the_borrowed_exemplars() {
    let probe = r#"
type Entry is { marker:Int, selected:&Int };
static mut clones:Int = 0;
implement Clone for Entry {
    fn clone(&self)->Self {
        unsafe { clones += 1; }
        Entry { marker:0, selected:&self.marker }
    }
}
fn probe_exemplars()->Int {
    let other = 7;
    let sample = Entry { marker:31, selected:&other };
    let separator = Entry { marker:42, selected:&other };
    let mut queue:Deque<Entry> = Deque.new();
    if queue.intersperse(&separator).len()!=0 { return 1; }
    queue.resize(3, &sample);
    if queue.len()!=3 || *queue.index(0).selected!=31 || *queue.index(2).selected!=31 { return 2; }
    let joined = queue.intersperse(&separator);
    if joined.len()!=5 || *joined.index(1).selected!=42 || *joined.index(3).selected!=42
        || *joined.index(4).selected!=0 || unsafe { clones!=8 } { return 3; }
    queue.resize(1,&sample);
    let single = queue.intersperse(&separator);
    if single.len()!=1 || *single.index(0).selected!=0 || unsafe { clones!=9 } { return 4; }
    let mut numbers:Deque<Int> = Deque.new();
    numbers.resize(2,7);
    let spaced = numbers.intersperse(9);
    if *spaced.index(0)!=7 || *spaced.index(1)!=9 || *spaced.index(2)!=7 { return 5; }
    73
}
"#;
    let module = joined_task::module_with_rosters(
        "collections/deque.vr", probe, &["deque_operations.symbols"],
    );
    joined_task::check_both_images(module, "core.collections.deque.probe_exemplars", 73);
}

#[test]
fn callbacks_preserve_the_original_slots_and_a_borrowed_accumulator() {
    let probe = r#"
type Sample is { number:Int, selected:&Int };
static mut copies:Int = 0;
static mut visits:Int = 0;
static mut releases:Int = 0;
type affine Count is { total:Int };
implement Drop for Count {
    fn drop(&mut self) { unsafe { releases+=1; } }
}
fn accumulate(mut acc:Count, s:&Sample)->Count { acc.total+=s.number; acc }
implement Clone for Sample {
    fn clone(&self)->Self {
        unsafe { copies += 1; }
        Sample { number:self.number, selected:&self.number }
    }
}
fn keep(s:&Sample)->Bool {
    unsafe { visits = visits*10+s.number; }
    s.number!=2
}
fn marker(s:&Sample)->&Int { &s.number }
fn odd(s:&Sample)->Maybe<&Int> {
    if s.number%2==1 { Maybe.Some(&s.number) } else { Maybe.None }
}
fn pair(s:&Sample)->List<&Int> { [&s.number,s.selected] }
fn latest(previous:&Int, s:&Sample)->&Int {
    if *previous<s.number { &s.number } else { previous }
}
fn probe_callbacks()->Int {
    let live = 7;
    let start = 0;
    let mut q:Deque<Sample> = Deque.new();
    if *q.fold(&start, latest)!=0 { return 1; }
    q.push_back(Sample {number:1, selected:&live});
    q.push_back(Sample {number:2, selected:&live});
    q.push_back(Sample {number:3, selected:&live});
    let chosen = q.filter(keep);
    if chosen.len()!=2 || *chosen.index(1).selected!=3
        || unsafe { copies!=2 || visits!=123 } { return 2; }
    unsafe { visits=0; }
    let (yes, no) = q.partition(keep);
    if yes.len()!=2 || no.len()!=1 || *yes.index(0).selected!=1
        || *no.index(0).selected!=2 || unsafe { copies!=5 || visits!=123 } { return 3; }
    let mapped:Deque<&Int> = q.map(marker);
    let filtered:Deque<&Int> = q.filter_map(odd);
    if mapped.len()!=3 || **mapped.index(1)!=2
        || filtered.len()!=2 || **filtered.index(1)!=3 { return 4; }
    let flat:Deque<&Int> = q.flat_map(pair);
    if flat.len()!=6 || **flat.index(4)!=3 || **flat.index(5)!=live { return 5; }
    if *q.fold(&start,latest)!=3 || *q.fold(&live,latest)!=live { return 6; }
    let ptr=&live;
    let joined = q.intersperse_with(|| Sample { number:9, selected:ptr });
    if joined.len()!=5 || *joined.index(0).selected!=1 || *joined.index(1).selected!=live
        || joined.index(3).number!=9 || unsafe { copies!=8 } { return 7; }
    {
        let count = q.fold(Count {total:0},accumulate);
        if count.total!=6 || unsafe { releases!=0 } { return 8; }
    }
    if unsafe { releases!=1 } { return 9; }
    73
}
"#;
    let module = joined_task::module_with_rosters(
        "collections/deque.vr", probe, &["deque_operations.symbols"],
    );
    joined_task::check_both_images(module, "core.collections.deque.probe_callbacks", 73);
}

#[test]
fn collecting_an_owned_integer_range_preserves_fifo_order() {
    let source = r#"
        type Counter is { current:Int };
        static mut polls:Int = 0;
        implement Iterator for Counter {
            type Item=Int;
            fn next(&mut self)->Maybe<Int> {
                unsafe { polls+=1; }
                if self.current>=3 { return Maybe.None; }
                let value=self.current;
                self.current+=1;
                Maybe.Some(value)
            }
        }
        fn collect_range()->Int {
            let values = Deque<Int>.from_iter(range(3,7).into_iter());
            if values.len()!=4 { return 1; }
            if *values.index(0)!=3 || *values.index(1)!=4 || *values.index(2)!=5
                || *values.index(3)!=6 { return 2; }
            let small = Deque<Int>.from_iter(Counter {current:0});
            if small.len()!=3 || *small.index(2)!=2 || unsafe { polls!=4 } { return 3; }
            let empty = Deque<Int>.from_iter(Counter {current:3});
            if empty.len()!=0 || unsafe { polls!=5 } { return 4; }
            73
        }
    "#;
    let module = joined_task::module_with_rosters(
        "collections/deque.vr", source, &["deque_operations.symbols"],
    );
    joined_task::check_both_images(module, "core.collections.deque.collect_range", 73);
}

#[test]
fn deduplication_preserves_the_ring_when_a_key_throws_and_drops_each_duplicate_once() {
    let probe = r#"
static mut CALLS: Int = 0;
static mut RETIRED: Int = 0;
static mut FAIL: Bool = true;
type affine Tag is { id: Int, group: Int };
implement PartialEq for Tag {
    fn eq(&self, other: &Tag) -> Bool { self.group == other.group }
}
implement Eq for Tag {}
type Group is { noise: Int, number: Int };
implement PartialEq for Group {
    fn eq(&self, other: &Group) -> Bool { self.number == other.number }
}
implement Eq for Group {}
fn group_key(tag: &Tag) -> Group { Group { noise:tag.id, number:tag.group } }
fn same_group(left: &Tag, right: &Tag) -> Bool { left.group == right.group }
implement Drop for Tag {
    fn drop(&mut self) { unsafe { RETIRED += 1 << (2 * self.id); } }
}
fn group(tag: &Tag) -> Int {
    unsafe { CALLS = CALLS * 10 + tag.id; }
    if tag.id == 3 && unsafe { FAIL } { throw 37; }
    tag.group
}
fn probe_dedup() -> Int {
    {
        let mut queue: Deque<Tag> = Deque.with_capacity(4);
        if queue.dedup_by_key(group) != 0 { return 1; }
        queue.push_back(Tag { id:0, group:0 });
        queue.pop_front();
        unsafe { RETIRED = 0; }
        queue.push_back(Tag { id:1, group:5 });
        queue.push_back(Tag { id:2, group:5 });
        queue.push_back(Tag { id:3, group:9 });
        queue.push_back(Tag { id:4, group:5 });
        let code = try { queue.dedup_by_key(group); 0 } recover |code| { code };
        if code != 37 || unsafe { CALLS != 1213 || RETIRED != 0 } { return 2; }
        if queue.len() != 4 || queue.index(0).id != 1 || queue.index(1).id != 2
            || queue.index(2).id != 3 || queue.index(3).id != 4 { return 3; }
        unsafe { CALLS = 0; FAIL = false; }
        if queue.dedup_by_key(group) != 1 || unsafe { CALLS != 121334 || RETIRED != 16 } { return 4; }
        if queue.len() != 3 || queue.index(0).id != 1 || queue.index(1).id != 3
            || queue.index(2).id != 4 { return 5; }
    }
    if unsafe { RETIRED != 340 } { return 6; }
    let mut values: Deque<Int> = Deque.new();
    values.push_back(1); values.push_back(1); values.push_back(2);
    if values.dedup() != 1 || *values.index(0) != 1 || *values.index(1) != 2 { return 7; }
    let mut tags: Deque<Tag> = Deque.new();
    tags.push_back(Tag { id:1,group:7 }); tags.push_back(Tag { id:2,group:7 });
    if tags.dedup() != 1 || tags.index(0).id != 1 { return 8; }
    tags.push_back(Tag { id:3,group:7 });
    if tags.dedup_by_key(group_key) != 1 || tags.index(0).id != 1 { return 9; }
    tags.push_back(Tag { id:4,group:7 });
    if tags.dedup_by(same_group) != 1 || tags.index(0).id != 1 { return 10; }
    73
}
"#;
    let module = joined_task::module_with_rosters(
        "collections/deque.vr", probe, &["deque_operations.symbols"],
    );
    joined_task::check_both_images(module, "core.collections.deque.probe_dedup", 73);
}
