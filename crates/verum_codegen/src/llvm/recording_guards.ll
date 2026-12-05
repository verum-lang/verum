; The zero-depth entry has the default enabled policy. All indices into these
; arrays are checked before either the entry or the depth is modified.
@__verum_guard_depth = internal thread_local global i32 0
@__verum_guard_seq = internal thread_local global i32 0
@__verum_guard_ids = internal thread_local global [GUARD_SLOTS x i32] zeroinitializer
@__verum_guard_modes = internal thread_local global [GUARD_SLOTS x i8] zeroinitializer

define hidden i64 @__verum_grad_guard_enter(i64 %mode) {
entry:
  %depth = load i32, ptr @__verum_guard_depth
  %sequence = load i32, ptr @__verum_guard_seq
  %room = icmp ult i32 %depth, GUARD_LIMIT
  %unused = icmp ne i32 %sequence, -1
  %valid = icmp ule i64 %mode, 2
  %safe = and i1 %room, %unused
  %ok = and i1 %safe, %valid
  br i1 %ok, label %push, label %invalid
push:
  %parent = getelementptr [GUARD_SLOTS x i8], ptr @__verum_guard_modes, i32 0, i32 %depth
  %before = load i8, ptr %parent
  %inference = icmp eq i8 %before, 2
  %requested = trunc i64 %mode to i8
  %effective = select i1 %inference, i8 2, i8 %requested
  %next = add i32 %depth, 1
  %id = add i32 %sequence, 1
  %id_ptr = getelementptr [GUARD_SLOTS x i32], ptr @__verum_guard_ids, i32 0, i32 %next
  %mode_ptr = getelementptr [GUARD_SLOTS x i8], ptr @__verum_guard_modes, i32 0, i32 %next
  store i32 %id, ptr %id_ptr
  store i8 %effective, ptr %mode_ptr
  store i32 %id, ptr @__verum_guard_seq
  store i32 %next, ptr @__verum_guard_depth
  %token = zext i32 %id to i64
  ret i64 %token
invalid:
  ret i64 0
}

define hidden i1 @__verum_grad_guard_exit(i64 %token) {
entry:
  %depth = load i32, ptr @__verum_guard_depth
  %active = icmp ne i32 %depth, 0
  %slot = getelementptr [GUARD_SLOTS x i32], ptr @__verum_guard_ids, i32 0, i32 %depth
  %current = load i32, ptr %slot
  %wide = zext i32 %current to i64
  %same = icmp eq i64 %wide, %token
  %ok = and i1 %active, %same
  br i1 %ok, label %pop, label %done
pop:
  %prior = sub i32 %depth, 1
  store i32 %prior, ptr @__verum_guard_depth
  br label %done
done:
  ret i1 %ok
}

define hidden i1 @__verum_grad_guard_enabled() {
entry:
  %depth = load i32, ptr @__verum_guard_depth
  %inactive = icmp eq i32 %depth, 0
  %slot = getelementptr [GUARD_SLOTS x i8], ptr @__verum_guard_modes, i32 0, i32 %depth
  %mode = load i8, ptr %slot
  %enabled = icmp eq i8 %mode, 1
  %record = or i1 %inactive, %enabled
  ret i1 %record
}

define hidden i32 @__verum_grad_guard_mark() {
entry:
  %mark = load i32, ptr @__verum_guard_seq
  ret i32 %mark
}

define hidden void @__verum_grad_guard_unwind(i32 %mark) {
entry:
  %depth = load i32, ptr @__verum_guard_depth
  br label %scan
scan:
  %i = phi i32 [ %depth, %entry ], [ %prev, %drop ]
  %slot = getelementptr [GUARD_SLOTS x i32], ptr @__verum_guard_ids, i32 0, i32 %i
  %id = load i32, ptr %slot
  %new = icmp ugt i32 %id, %mark
  br i1 %new, label %drop, label %done
drop:
  %prev = sub i32 %i, 1
  br label %scan
done:
  store i32 %i, ptr @__verum_guard_depth
  ret void
}
