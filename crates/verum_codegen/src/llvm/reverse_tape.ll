; The shared scalar recorder owns one mutable tape. A completed VJP takes
; ownership of its nodes. Calls replay that tape without invoking the callback.
; The VBC handle is a nonzero u32, never an address. Handles are unique across
; threads, but only the recording thread may find or mutate the retained tape.
%ReverseTape = type { ptr, ptr, i64, i64, i32 }
@reverse_last_handle = internal global i32 0, align 4
@reverse_scope = internal thread_local global i32 0
@reverse_tapes = internal thread_local global ptr null
@reverse_bytes = internal thread_local global i64 0
@reverse_count = internal thread_local global i64 0

define hidden i1 @__verum_reverse_active() {
  %owner = load ptr, ptr @hess_owner
  %scalar = icmp eq ptr %owner, null
  %id = load i64, ptr @__verum_hessian_id
  %open = icmp ne i64 %id, 0
  %active = and i1 %open, %scalar
  ret i1 %active
}

define hidden i64 @__verum_reverse_begin(i32 %scope) {
entry:
  ; Node zero is the constant sink. Node one is the single input.
  %id = call i64 @scalar_open(ptr null, i64 1)
  %ok = icmp ne i64 %id, 0
  br i1 %ok, label %remember, label %done
remember:
  store i32 %scope, ptr @reverse_scope
  br label %done
done:
  ret i64 %id
}

define internal i32 @reverse_handle() {
entry:
  br label %retry
retry:
  %last = load atomic i32, ptr @reverse_last_handle monotonic, align 4
  %full = icmp eq i32 %last, -1
  br i1 %full, label %exhausted, label %reserve
reserve:
  %next = add i32 %last, 1
  %exchange = cmpxchg ptr @reverse_last_handle, i32 %last, i32 %next monotonic monotonic
  %ok = extractvalue { i32, i1 } %exchange, 1
  br i1 %ok, label %done, label %retry
done:
  ret i32 %next
exhausted:
  ret i32 0
}

define hidden i64 @__verum_reverse_finish(i64 %owned, i32 %scope, i64 %output) {
entry:
  %reverse = call i1 @__verum_reverse_active()
  %id = load i64, ptr @__verum_hessian_id
  %same_frame = icmp eq i64 %owned, %id
  %recorded = load i32, ptr @reverse_scope
  %same_scope = icmp eq i32 %scope, %recorded
  %count = load i64, ptr @hess_count
  %valid_output = icmp ult i64 %output, %count
  %owner = and i1 %reverse, %same_frame
  %target = and i1 %same_scope, %valid_output
  %valid = and i1 %owner, %target
  br i1 %valid, label %limits, label %fail
limits:
  ; No release opcode exists for a copyable VJP handle. Bound both the
  ; per-thread storage and the worst-case length of a handle lookup.
  %end = getelementptr %ReverseTape, ptr null, i64 1
  %size = ptrtoint ptr %end to i64
  %stride = call i64 @hess_node_size()
  %capacity = load i64, ptr @hess_capacity
  %bytes = mul i64 %stride, %capacity
  %retained = load i64, ptr @reverse_bytes
  %total = add i64 %bytes, %retained
  %needed = add i64 %total, %size
  %fits = icmp ule i64 %needed, STORAGE_LIMIT
  %previous = load i64, ptr @reverse_count
  %next = add i64 %previous, 1
  %bounded = icmp ult i64 %next, NODE_LIMIT
  %room = and i1 %fits, %bounded
  br i1 %room, label %reserve, label %fail
reserve:
  %key = call i32 @reverse_handle()
  %available = icmp ne i32 %key, 0
  br i1 %available, label %allocate, label %fail
allocate:
  %tape = call ptr @verum_alloc(i64 %size)
  %allocated = icmp ne ptr %tape, null
  br i1 %allocated, label %publish, label %fail
publish:
  %head = load ptr, ptr @reverse_tapes
  %nodes = load ptr, ptr @hess_nodes
  %a = insertvalue %ReverseTape zeroinitializer, ptr %head, 0
  %b = insertvalue %ReverseTape %a, ptr %nodes, 1
  %c = insertvalue %ReverseTape %b, i64 %count, 2
  %d = insertvalue %ReverseTape %c, i64 %output, 3
  %e = insertvalue %ReverseTape %d, i32 %key, 4
  store %ReverseTape %e, ptr %tape
  store ptr %tape, ptr @reverse_tapes
  store i64 %needed, ptr @reverse_bytes
  store i64 %next, ptr @reverse_count
  call void @scalar_detach()
  %handle = zext i32 %key to i64
  ret i64 %handle
fail:
  ret i64 0
}

define hidden { i1, double } @__verum_reverse_apply(i64 %handle, double %seed) {
entry:
  %head = load ptr, ptr @reverse_tapes
  br label %lookup
lookup:
  %p = phi ptr [ %head, %entry ], [ %next, %inspect ]
  %found = icmp ne ptr %p, null
  br i1 %found, label %inspect, label %invalid
inspect:
  %tape = load %ReverseTape, ptr %p
  %next = extractvalue %ReverseTape %tape, 0
  %key = extractvalue %ReverseTape %tape, 4
  %id = zext i32 %key to i64
  %same = icmp eq i64 %id, %handle
  br i1 %same, label %apply, label %lookup
apply:
  %base = extractvalue %ReverseTape %tape, 1
  %count = extractvalue %ReverseTape %tape, 2
  %output = extractvalue %ReverseTape %tape, 3
  call void @scalar_sweep(ptr %base, i64 %count, i64 1, i64 %output, double %seed)
  %leaf = getelementptr %HessNode, ptr %base, i64 1, i32 7
  %gradient = load double, ptr %leaf
  %value = insertvalue { i1, double } { i1 true, double 0.0 }, double %gradient, 1
  ret { i1, double } %value
invalid:
  ret { i1, double } zeroinitializer
}
