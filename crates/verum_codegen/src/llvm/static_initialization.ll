; Source constructors run after verum_runtime_init. The startup thread executes
; the original interleaved order. Later threads execute only their declarations.
@__verum_static_phase = internal global i8 0
@__verum_booting_statics = internal thread_local global i1 false
@__verum_thread_statics_busy = internal thread_local global i1 false
@__verum_thread_statics_done = internal thread_local global i1 false

declare i1 @__verum_invoke_static(i32)
declare i1 @__verum_invoke_thread_static(i32)
declare void @verum_defer_push(ptr, i64)
declare void @verum_defer_pop()

define internal void @__verum_abandon_boot(i64 %ignored) {
  store i1 false, ptr @__verum_booting_statics
  store atomic i8 0, ptr @__verum_static_phase release, align 1
  ret void
}

define internal void @__verum_abandon_thread_statics(i64 %ignored) {
  store i1 false, ptr @__verum_thread_statics_busy
  ret void
}

define void @__verum_ensure_thread_statics() {
entry:
  %done = load i1, ptr @__verum_thread_statics_done
  %busy = load i1, ptr @__verum_thread_statics_busy
  %boot = load i1, ptr @__verum_booting_statics
  %started = or i1 %busy, %boot
  %local = or i1 %done, %started
  br i1 %local, label %return, label %published
published:
  %phase = load atomic i8, ptr @__verum_static_phase acquire, align 1
  ; A constructor can start and join a worker before startup finishes.
  ; Its new thread still owns its own initialized declarations.
  %ready = icmp ne i8 %phase, 0
  br i1 %ready, label %start, label %return
start:
  store i1 true, ptr @__verum_thread_statics_busy
  call void @verum_defer_push(ptr @__verum_abandon_thread_statics, i64 0)
  br label %next
next:
  %index = phi i32 [ 0, %start ], [ %successor, %advance ]
  %ran = call i1 @__verum_invoke_thread_static(i32 %index)
  br i1 %ran, label %advance, label %finish
advance:
  %successor = add i32 %index, 1
  br label %next
finish:
  call void @verum_defer_pop()
  store i1 true, ptr @__verum_thread_statics_done
  store i1 false, ptr @__verum_thread_statics_busy
  br label %return
return:
  ret void
}

define void @__verum_static_init() {
entry:
  %own = load i1, ptr @__verum_booting_statics
  br i1 %own, label %return, label %claim
claim:
  %prior = cmpxchg ptr @__verum_static_phase, i8 0, i8 1 acq_rel acquire
  %phase = extractvalue { i8, i1 } %prior, 0
  switch i8 %phase, label %wait [ i8 0, label %start
                                  i8 2, label %worker ]
wait:
  %observed = load atomic i8, ptr @__verum_static_phase acquire, align 1
  %pending = icmp eq i8 %observed, 1
  br i1 %pending, label %wait, label %claim
start:
  store i1 true, ptr @__verum_booting_statics
  call void @verum_defer_push(ptr @__verum_abandon_boot, i64 0)
  br label %next
next:
  %index = phi i32 [ 0, %start ], [ %successor, %advance ]
  %ran = call i1 @__verum_invoke_static(i32 %index)
  br i1 %ran, label %advance, label %finish
advance:
  %successor = add i32 %index, 1
  br label %next
finish:
  call void @verum_defer_pop()
  store i1 true, ptr @__verum_thread_statics_done
  store i1 false, ptr @__verum_booting_statics
  store atomic i8 2, ptr @__verum_static_phase release, align 1
  br label %return
worker:
  call void @__verum_ensure_thread_statics()
  br label %return
return:
  ret void
}
