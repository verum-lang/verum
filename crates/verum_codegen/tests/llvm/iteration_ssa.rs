//! T6652. Rebuild each consumer independently. This exercises the physical
//! check without using an obsolete body seal to reject changed instructions.
use crate::llvm::native_call::iteration_step::iteration_ssa::closed;
use verum_llvm::{context::Context, memory_buffer::MemoryBuffer};

const IR: &str = r#"
declare i64 @next()
declare void @observe(i64)
@count = internal thread_local global i64 0
define void @consume() {
entry:
  %slot = alloca i64, align 8
  %flag = alloca i64, align 8
  %item = alloca i64, align 8
  %raw = call i64 @next()
  store i64 %raw, ptr %slot
  %t = load i64, ptr %slot
  %test = add i64 %t, 0
  %p = inttoptr i64 %test to ptr
  %z = icmp eq ptr %p, null
  br i1 %z, label %null, label %nonnull
null:
  br label %checked
nonnull:
  %a = getelementptr inbounds i8, ptr %p, i64 24
  %tag = load i32, ptr %a
  %yes = icmp eq i32 %tag, 0
  %ext = zext i1 %yes to i64
  br label %checked
checked:
  %match = phi i64 [ 1, %null ], [ %ext, %nonnull ]
  store i64 %match, ptr %flag
  %f = load i64, ptr %flag
  %cond = icmp ne i64 %f, 0
  br i1 %cond, label %end, label %project
project:
  %x = load i64, ptr %slot
  %payload = add i64 %x, 0
  %q = inttoptr i64 %payload to ptr
  %n = icmp eq ptr %q, null
  br i1 %n, label %merged, label %read
read:
  %b = getelementptr inbounds i8, ptr %q, i64 32
  %value = load i64, ptr %b
  br label %merged
merged:
  %out = phi i64 [ 0, %project ], [ %value, %read ]
  store i64 %out, ptr %item
  ret void
end:
  ret void
}
"#;

fn accepts(ir: &str) -> bool {
    let context = Context::create();
    let module = context
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(),
            "iteration-ssa",
        ))
        .unwrap();
    module.verify().unwrap();
    let blocks = module.get_function("consume").unwrap().get_basic_blocks();
    let named = |name: &str| {
        blocks
            .iter()
            .flat_map(|b| b.get_instructions())
            .find(|i| {
                i.get_name()
                    .is_some_and(|s| s.to_bytes() == name.as_bytes())
            })
            .unwrap()
    };
    let branch = named("cond")
        .get_parent()
        .unwrap()
        .get_terminator()
        .unwrap();
    let raw = named("raw");
    closed(&module, raw, raw, named("test"), named("payload"), branch).is_some()
}

#[test]
fn both_fields_require_one_exact_inbounds_byte_index() {
    assert!(accepts(IR));
    for (old, new) in [
        (
            "inbounds i8, ptr %p, i64 24",
            "inbounds i16, ptr %p, i64 24",
        ),
        (
            "inbounds i8, ptr %q, i64 32",
            "inbounds [1 x i8], ptr %q, i64 32, i64 -8",
        ),
        ("inbounds i8, ptr %q", "i8, ptr %q"),
        ("ptr %q, i64 32", "ptr %q, i32 32"),
        ("ptr %q, i64 32", "ptr %p, i64 32"),
        ("ptr %q, i64 32", "ptr %q, i64 24"),
        ("load i64, ptr %b", "load volatile i64, ptr %b"),
        (
            "load i32, ptr %a",
            "load atomic i32, ptr %a monotonic, align 4",
        ),
    ] {
        assert!(!accepts(&IR.replace(old, new)), "accepted {new}");
    }
}

#[test]
fn the_scalar_projection_never_licenses_an_extra_live_wrapper() {
    assert!(accepts(IR));
    for (old, new) in [
        (
            "store i64 %out, ptr %item",
            "store i64 %out, ptr %item\n  store i64 %raw, ptr %slot\n  %stale = load i64, ptr %slot",
        ),
        ("end:", "end:\n  call void @observe(i64 %raw)"),
        ("end:", "end:\n  call void @observe(i64 %t)"),
        ("end:", "end:\n  call void @observe(i64 %test)"),
        ("end:", "end:\n  %alias = getelementptr i8, ptr %p, i64 0"),
        (
            "store i64 %out, ptr %item",
            "store i64 %out, ptr %item\n  call void @observe(i64 %payload)",
        ),
        (
            "store i64 %out, ptr %item",
            "store i64 %out, ptr %item\n  %stale = ptrtoint ptr %q to i64",
        ),
        ("%t = load", "%alias = load i64, ptr %slot\n  %t = load"),
        ("%x = load", "store i64 0, ptr %slot\n  %x = load"),
        ("%tag = load", "%alias = load i32, ptr %a\n  %tag = load"),
        ("%f = load", "store i64 1, ptr %flag\n  %f = load"),
        ("icmp eq ptr %p", "icmp ne ptr %p"),
        ("icmp eq ptr %q", "icmp ne ptr %q"),
        ("[ 0, %project ]", "[ 42, %project ]"),
        ("[ 1, %null ]", "[ 0, %null ]"),
        ("project:", "other:\n  br label %project\nproject:"),
    ] {
        assert!(!accepts(&IR.replace(old, new)), "accepted {new}");
    }
}

#[test]
fn the_optional_tick_must_not_touch_the_spill() {
    let tick =
        "%c = load i64, ptr @count\n  %inc = add i64 %c, 1\n  store i64 %inc, ptr @count\n  ";
    let counted = IR.replace("%t = load", &format!("{tick}%t = load"));
    assert!(accepts(&counted));
    assert!(!accepts(
        &counted.replace("internal thread_local", "internal")
    ));
    let forged = tick.replace("@count", "%slot");
    assert!(!accepts(
        &IR.replace("%t = load", &format!("{forged}%t = load"))
    ));
}
