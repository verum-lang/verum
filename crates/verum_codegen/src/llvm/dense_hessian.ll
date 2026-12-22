; Reached scalar operations keep their two parents, first and second local
; partials, adjoint, tangent and directional adjoint. Node zero is constant.
%HessNode = type { i64, i64, double, double, double, double, double, double, double, double }
@__verum_hessian_id = hidden thread_local global i64 0
@hess_sequence = internal thread_local global i64 0
@hess_count = internal thread_local global i64 0
@hess_capacity = internal thread_local global i64 0
@hess_inputs = internal thread_local global i64 0
@hess_owner = internal thread_local global ptr null
@hess_nodes = internal thread_local global ptr null
declare ptr @verum_alloc(i64)
declare void @verum_dealloc(ptr,i64)
declare ptr @verum_internal_memset(ptr,i32,i64)
declare ptr @verum_internal_memcpy(ptr,ptr,i64)
declare ptr @verum_list_allocate_storage(i64,i32)
declare {i1,ptr,i64} @verum_list_storage_address_checked(ptr,i64,i64)

define internal i64 @hess_node_size() {
  %end = getelementptr %HessNode, ptr null, i64 1
  %size = ptrtoint ptr %end to i64
  ret i64 %size
}

define internal i1 @hess_reserve(i64 %wanted) {
entry:
  %old = load i64, ptr @hess_capacity
  %fit = icmp ule i64 %wanted, %old
  br i1 %fit, label %ready, label %grow
grow:
  %valid = icmp ule i64 %wanted, NODE_LIMIT
  br i1 %valid, label %allocate, label %failed
allocate:
  %twice = shl i64 %old, 1
  %small = icmp ult i64 %twice, 16
  %minimum = select i1 %small, i64 16, i64 %twice
  %more = icmp ugt i64 %wanted, %minimum
  %preferred = select i1 %more, i64 %wanted, i64 %minimum
  %large = icmp ugt i64 %preferred, NODE_LIMIT
  %new = select i1 %large, i64 NODE_LIMIT, i64 %preferred
  %width = call i64 @hess_node_size()
  %bytes = mul i64 %width, %new
  %fresh = call ptr @verum_alloc(i64 %bytes)
  %good = icmp ne ptr %fresh, null
  br i1 %good, label %copy, label %failed
copy:
  %zero = call ptr @verum_internal_memset(ptr %fresh, i32 0, i64 %bytes)
  %previous = load ptr, ptr @hess_nodes
  %has_previous = icmp ne ptr %previous, null
  br i1 %has_previous, label %move, label %publish
move:
  %oldbytes = mul i64 %width, %old
  %copied = call ptr @verum_internal_memcpy(ptr %fresh, ptr %previous, i64 %oldbytes)
  call void @verum_dealloc(ptr %previous, i64 %oldbytes)
  br label %publish
publish:
  store ptr %fresh, ptr @hess_nodes
  store i64 %new, ptr @hess_capacity
  br label %ready
ready:
  ret i1 true
failed:
  ret i1 false
}

define hidden void @__verum_hessian_discard() {
entry:
  %nodes = load ptr, ptr @hess_nodes
  %live = icmp ne ptr %nodes, null
  br i1 %live, label %free, label %done
free:
  %cap = load i64, ptr @hess_capacity
  %width = call i64 @hess_node_size()
  %bytes = mul i64 %width, %cap
  call void @verum_dealloc(ptr %nodes,i64 %bytes)
  call void @scalar_detach()
  br label %done
done:
  ret void
}

define internal void @scalar_detach() {
  store ptr null, ptr @hess_nodes
  store ptr null, ptr @hess_owner
  store i64 0, ptr @hess_capacity
  store i64 0, ptr @hess_count
  store i64 0, ptr @hess_inputs
  store i64 0, ptr @__verum_hessian_id
  ret void
}

define internal i64 @scalar_open(ptr %owner, i64 %n) {
entry:
  %active = load i64, ptr @__verum_hessian_id
  %closed = icmp eq i64 %active, 0
  %next = load i64, ptr @hess_sequence
  %hasid = icmp ult i64 %next, 4294967295
  %available = and i1 %closed, %hasid
  br i1 %available, label %allocation, label %fail
allocation:
  %size = add i64 %n, 1
  %allocated = call i1 @hess_reserve(i64 %size)
  br i1 %allocated, label %open, label %fail
open:
  %handle = add i64 %next, 1
  store i64 %handle, ptr @hess_sequence
  store i64 %handle, ptr @__verum_hessian_id
  store ptr %owner, ptr @hess_owner
  store i64 %n, ptr @hess_inputs
  store i64 %size, ptr @hess_count
  ret i64 %handle
fail:
  ret i64 0
}

define hidden i64 @__verum_hessian_begin(ptr %owner) {
entry:
  %vector = icmp ne ptr %owner, null
  br i1 %vector, label %layout, label %fail
layout:
  %shape = call {i1,ptr,i64} @verum_list_storage_address_checked(ptr %owner,i64 0,i64 0)
  %good = extractvalue {i1,ptr,i64} %shape, 0
  %width = extractvalue {i1,ptr,i64} %shape, 2
  %slots = icmp eq i64 %width, 8
  %ok = and i1 %good, %slots
  br i1 %ok, label %length, label %fail
length:
  %lp = getelementptr i8, ptr %owner, i64 LIST_LENGTH
  %n = load i64, ptr %lp
  %fits = icmp ult i64 %n, NODE_LIMIT
  br i1 %fits, label %point_values, label %fail
point_values:
  %scalars=call i1 @hess_finite_list(ptr %owner,i64 %n)
  br i1 %scalars,label %allocation,label %fail
allocation:
  %handle = call i64 @scalar_open(ptr %owner, i64 %n)
  ret i64 %handle
fail:
  ret i64 0
}

define hidden i64 @__verum_hessian_coordinate(ptr %owner, i64 %index) {
entry:
  %point = load ptr, ptr @hess_owner
  %id = load i64, ptr @__verum_hessian_id
  %open = icmp ne i64 %id, 0
  %same = icmp eq ptr %point, %owner
  %vector = icmp ne ptr %point, null
  %matching = and i1 %open, %same
  %record = and i1 %vector, %matching
  %n = load i64, ptr @hess_inputs
  %in = icmp ult i64 %index, %n
  %yes = and i1 %record, %in
  %node = add i64 %index, 1
  %result = select i1 %yes, i64 %node, i64 0
  ret i64 %result
}

define hidden i64 @__verum_hessian_append(i64 %a, i64 %b, double %ja, double %jb, double %haa, double %hab, double %hbb) {
entry:
  %any = or i64 %a,%b
  %dependent = icmp ne i64 %any,0
  br i1 %dependent, label %validate, label %constant
validate:
  %v0=call i1 @hess_finite(double %ja)
  %v1=call i1 @hess_finite(double %jb)
  %v2=call i1 @hess_finite(double %haa)
  %v3=call i1 @hess_finite(double %hab)
  %v4=call i1 @hess_finite(double %hbb)
  %p0=and i1 %v0,%v1
  %p1=and i1 %v2,%v3
  %p2=and i1 %p0,%p1
  %valid=and i1 %p2,%v4
  br i1 %valid,label %space,label %failed
space:
  %id = load i64, ptr @hess_count
  %next = add i64 %id,1
  %ok = call i1 @hess_reserve(i64 %next)
  br i1 %ok, label %write, label %failed
write:
  %base = load ptr, ptr @hess_nodes
  %dst = getelementptr %HessNode, ptr %base, i64 %id
  %0 = insertvalue %HessNode zeroinitializer, i64 %a,0
  %1 = insertvalue %HessNode %0, i64 %b,1
  %2 = insertvalue %HessNode %1, double %ja,2
  %3 = insertvalue %HessNode %2, double %jb,3
  %4 = insertvalue %HessNode %3, double %haa,4
  %5 = insertvalue %HessNode %4, double %hab,5
  %6 = insertvalue %HessNode %5, double %hbb,6
  store %HessNode %6, ptr %dst
  store i64 %next, ptr @hess_count
  ret i64 %id
constant:
  ret i64 0
failed:
  ret i64 -1
}

define internal void @hess_add(ptr %slot, double %term) {
  %before = load double, ptr %slot
  %after = fadd double %before,%term
  store double %after, ptr %slot
  ret void
}

define hidden ptr @__verum_hessian_end(i64 %scope, i64 %output) {
  %matrix = call ptr @hess_finish(i64 %scope,i64 %output,ptr null,i1 false)
  ret ptr %matrix
}
define hidden i1 @__verum_hessian_direction_shape(ptr %direction) {
  %layout = call {i1,ptr,i64} @verum_list_storage_address_checked(ptr %direction,i64 0,i64 0)
  %valid = extractvalue {i1,ptr,i64} %layout,0
  %width = extractvalue {i1,ptr,i64} %layout,2
  %slots = icmp eq i64 %width,8
  %supported = and i1 %valid,%slots
  br i1 %supported,label %length,label %fail
length:
  %extent_ptr = getelementptr i8,ptr %direction,i64 LIST_LENGTH
  %extent = load i64,ptr %extent_ptr
  %coordinates = load i64,ptr @hess_inputs
  %same = icmp eq i64 %extent,%coordinates
  ret i1 %same
fail:
  ret i1 false
}

define hidden ptr @__verum_hessian_product(i64 %scope,i64 %output,ptr %direction) {
  %vector = call ptr @hess_finish(i64 %scope,i64 %output,ptr %direction,i1 true)
  ret ptr %vector
}
; Each application has an independent cotangent. Accumulate both edges
; separately even when the same parent occurs twice, as in x*x.
define internal void @scalar_sweep(ptr %base, i64 %count, i64 %n, i64 %output, double %weight) {
entry:
  br label %reset
reset:
  %i = phi i64 [0,%entry],[%next,%clear]
  %needed = icmp ult i64 %i,%count
  br i1 %needed, label %clear, label %seed
clear:
  %slot = getelementptr %HessNode, ptr %base, i64 %i, i32 7
  store double 0.0, ptr %slot
  %next = add i64 %i,1
  br label %reset
seed:
  %seedp = getelementptr %HessNode, ptr %base, i64 %output, i32 7
  %seedval = icmp ne i64 %output,0
  %seedweight = select i1 %seedval, double %weight, double 0.0
  store double %seedweight, ptr %seedp
  br label %adj_test
adj_test:
  %top = phi i64 [%count,%seed],[%j,%adj_next]
  %j = sub i64 %top,1
  %more = icmp ugt i64 %j,%n
  br i1 %more,label %adj,label %done
adj:
  %node = getelementptr %HessNode, ptr %base, i64 %j
  %v = load %HessNode, ptr %node
  %w = extractvalue %HessNode %v,7
  %nonzero = fcmp une double %w,0.0
  br i1 %nonzero,label %adj_apply,label %adj_next
adj_apply:
  %la = extractvalue %HessNode %v,0
  %lb = extractvalue %HessNode %v,1
  %ja = extractvalue %HessNode %v,2
  %jb = extractvalue %HessNode %v,3
  %aw = fmul double %w,%ja
  %bw = fmul double %w,%jb
  %wa = getelementptr %HessNode, ptr %base, i64 %la,i32 7
  %wb = getelementptr %HessNode, ptr %base, i64 %lb,i32 7
  call void @hess_add(ptr %wa,double %aw)
  call void @hess_add(ptr %wb,double %bw)
  br label %adj_next
adj_next:
  br label %adj_test
done:
  ret void
}

define internal ptr @hess_finish(i64 %scope, i64 %output, ptr %direction, i1 %product) {
entry:
  %active = load i64, ptr @__verum_hessian_id
  %same = icmp eq i64 %active, %scope
  %open = icmp ne i64 %active, 0
  %owner = load ptr, ptr @hess_owner
  %vector = icmp ne ptr %owner, null
  %matching = and i1 %same,%open
  %proper = and i1 %matching,%vector
  %count = load i64, ptr @hess_count
  %covers = icmp ult i64 %output,%count
  %valid = and i1 %proper,%covers
  br i1 %valid, label %prepare, label %fail
prepare:
  %base = load ptr, ptr @hess_nodes
  %n = load i64, ptr @hess_inputs
  %full = icmp ule i64 %n, MAX_DIM
  %size_ok = or i1 %product,%full
  br i1 %size_ok,label %inspect,label %fail
inspect:
  br i1 %product,label %direction_shape,label %allocate_result
direction_shape:
  %dv = call {i1,ptr,i64} @verum_list_storage_address_checked(ptr %direction,i64 0,i64 %n)
  %gooddir = extractvalue {i1,ptr,i64} %dv,0
  %dir_width = extractvalue {i1,ptr,i64} %dv,2
  %dir_slots = icmp eq i64 %dir_width,8
  %dir_ptr = extractvalue {i1,ptr,i64} %dv,1
  %dir_encoding = and i1 %gooddir,%dir_slots
  br i1 %dir_encoding,label %dir_length,label %fail
dir_length:
  %dp = getelementptr i8,ptr %direction,i64 LIST_LENGTH
  %dl = load i64,ptr %dp
  %same_length = icmp eq i64 %dl,%n
  br i1 %same_length,label %direction_values,label %fail
direction_values:
  %scalars=call i1 @hess_finite_list(ptr %direction,i64 %n)
  br i1 %scalars,label %allocate_result,label %fail
allocate_result:
  %dir_data = phi ptr [null,%inspect],[%dir_ptr,%direction_values]
  %rows = select i1 %product,i64 1,i64 %n
  %n2 = mul i64 %rows,%n
  %result = call ptr @verum_list_allocate_storage(i64 %n2,i32 LIST_ENCODING)
  %allocated = icmp ne ptr %result,null
  br i1 %allocated,label %result_extent,label %fail
result_extent:
  %outlen = getelementptr i8, ptr %result, i64 LIST_LENGTH
  store i64 %n2, ptr %outlen
  %ref = call {i1,ptr,i64} @verum_list_storage_address_checked(ptr %result,i64 0,i64 %n2)
  %ok = extractvalue {i1,ptr,i64} %ref,0
  br i1 %ok,label %seed,label %fail
seed:
  %data = extractvalue {i1,ptr,i64} %ref,1
  call void @scalar_sweep(ptr %base, i64 %count, i64 %n, i64 %output, double 1.0)
  br label %row_test
row_test:
  %row = phi i64 [0,%seed],[%nextrow,%row_next]
  %more_rows = icmp ult i64 %row,%rows
  br i1 %more_rows,label %clear_test,label %done
clear_test:
  %ci = phi i64 [0,%row_test],[%ci_next,%clear]
  %more_nodes = icmp ult i64 %ci,%count
  br i1 %more_nodes,label %clear,label %seedrow
clear:
  %t = getelementptr %HessNode, ptr %base, i64 %ci,i32 8
  %d = getelementptr %HessNode, ptr %base, i64 %ci,i32 9
  store double 0.0,ptr %t
  store double 0.0,ptr %d
  %ci_next = add i64 %ci,1
  br label %clear_test
seedrow:
  br i1 %product,label %dir_test,label %unit_seed
dir_test:
  %di = phi i64 [0,%seedrow],[%di_next,%copy_dir]
  %hasdir = icmp ult i64 %di,%n
  br i1 %hasdir,label %copy_dir,label %seeds_done
copy_dir:
  %din = getelementptr double,ptr %dir_data,i64 %di
  %component = load double,ptr %din
  %di_next = add i64 %di,1
  %tdir = getelementptr %HessNode,ptr %base,i64 %di_next,i32 8
  store double %component,ptr %tdir
  br label %dir_test
unit_seed:
  %seedid = add i64 %row,1
  %seedtan = getelementptr %HessNode, ptr %base,i64 %seedid,i32 8
  store double 1.0,ptr %seedtan
  br label %seeds_done
seeds_done:
  %first = add i64 %n,1
  br label %prop_test
prop_test:
  %fi = phi i64 [%first,%seeds_done],[%fi_next,%prop]
  %hasop = icmp ult i64 %fi,%count
  br i1 %hasop,label %prop,label %back_test
prop:
  %fnode = getelementptr %HessNode,ptr %base,i64 %fi
  %fv = load %HessNode,ptr %fnode
  %fa = extractvalue %HessNode %fv,0
  %fb = extractvalue %HessNode %fv,1
  %fja = extractvalue %HessNode %fv,2
  %fjb = extractvalue %HessNode %fv,3
  %fta = getelementptr %HessNode,ptr %base,i64 %fa,i32 8
  %ftb = getelementptr %HessNode,ptr %base,i64 %fb,i32 8
  %tx = load double,ptr %fta
  %ty = load double,ptr %ftb
  %sx = fmul double %fja,%tx
  %sy = fmul double %fjb,%ty
  %sum = fadd double %sx,%sy
  %ft = getelementptr %HessNode,ptr %fnode,i64 0,i32 8
  store double %sum,ptr %ft
  %fi_next = add i64 %fi,1
  br label %prop_test
back_test:
  %limit = phi i64 [%count,%prop_test],[%bi,%back_next]
  %bi = sub i64 %limit,1
  %reverse = icmp ugt i64 %bi,%n
  br i1 %reverse,label %back,label %cols_test
back:
  %bnode = getelementptr %HessNode,ptr %base,i64 %bi
  %bv = load %HessNode,ptr %bnode
  %weight = extractvalue %HessNode %bv,7
  %dir_adjoint = extractvalue %HessNode %bv,9
  %weight_used = fcmp une double %weight,0.0
  %dir_used = fcmp une double %dir_adjoint,0.0
  %used = or i1 %weight_used,%dir_used
  br i1 %used,label %back_apply,label %back_next
back_apply:
  %ia = extractvalue %HessNode %bv,0
  %ib = extractvalue %HessNode %bv,1
  %ga = extractvalue %HessNode %bv,2
  %gb = extractvalue %HessNode %bv,3
  %aa = extractvalue %HessNode %bv,4
  %ab = extractvalue %HessNode %bv,5
  %bb = extractvalue %HessNode %bv,6
  %atp = getelementptr %HessNode,ptr %base,i64 %ia,i32 8
  %btp = getelementptr %HessNode,ptr %base,i64 %ib,i32 8
  %at = load double,ptr %atp
  %bt = load double,ptr %btp
  %ata = fmul double %aa,%at
  %atb = fmul double %ab,%bt
  %bta = fmul double %ab,%at
  %btb = fmul double %bb,%bt
  %asum = fadd double %ata,%atb
  %bsum = fadd double %bta,%btb
  %atotal = fmul double %weight,%asum
  %btotal = fmul double %weight,%bsum
  %ad = fmul double %dir_adjoint,%ga
  %bd = fmul double %dir_adjoint,%gb
  %aresult = fadd double %ad,%atotal
  %bresult = fadd double %bd,%btotal
  %dap = getelementptr %HessNode,ptr %base,i64 %ia,i32 9
  %dbp = getelementptr %HessNode,ptr %base,i64 %ib,i32 9
  call void @hess_add(ptr %dap,double %aresult)
  call void @hess_add(ptr %dbp,double %bresult)
  br label %back_next
back_next:
  br label %back_test
cols_test:
  %col = phi i64 [0,%back_test],[%nextcol,%cols]
  %more_cols = icmp ult i64 %col,%n
  br i1 %more_cols,label %cols,label %row_next
cols:
  %cid = add i64 %col,1
  %h = getelementptr %HessNode,ptr %base,i64 %cid,i32 9
  %derivative = load double,ptr %h
  %stride = mul i64 %row,%n
  %idx = add i64 %stride,%col
  %cell = getelementptr double,ptr %data,i64 %idx
  store double %derivative,ptr %cell
  %nextcol = add i64 %col,1
  br label %cols_test
row_next:
  %nextrow = add i64 %row,1
  br label %row_test
done:
  call void @__verum_hessian_discard()
  ret ptr %result
fail:
  ret ptr null
}

; Opcode-specific local derivatives are appended only for reached data dependencies.
define hidden i64 @__verum_hessian_binary(i32 %op, i64 %a,i64 %b,double %x,double %y) {
  %ids = or i64 %a,%b
  %live = icmp ne i64 %ids,0
  br i1 %live,label %dispatch,label %zero
dispatch:
  switch i32 %op,label %missing [i32 0,label %add i32 1,label %sub i32 2,label %mul i32 3,label %div]
add:
  %plus = call i64 @__verum_hessian_append(i64 %a,i64 %b,double 1.0,double 1.0,double 0.0,double 0.0,double 0.0)
  ret i64 %plus
sub:
  %minus = call i64 @__verum_hessian_append(i64 %a,i64 %b,double 1.0,double -1.0,double 0.0,double 0.0,double 0.0)
  ret i64 %minus
mul:
  %times = call i64 @__verum_hessian_append(i64 %a,i64 %b,double %y,double %x,double 0.0,double 1.0,double 0.0)
  ret i64 %times
div:
  %inverse = fdiv double 1.0,%y
  %out = fdiv double %x,%y
  %negative = fneg double %out
  %jb = fmul double %negative,%inverse
  %square = fmul double %inverse,%inverse
  %ab = fneg double %square
  %twice = fmul double 2.0,%out
  %bb = fmul double %twice,%square
  %quot = call i64 @__verum_hessian_append(i64 %a,i64 %b,double %inverse,double %jb,double 0.0,double %ab,double %bb)
  ret i64 %quot
zero:
  ret i64 0
missing:
  ret i64 -1
}

declare double @llvm.sin.f64(double)
declare double @llvm.cos.f64(double)
declare double @llvm.exp.f64(double)
declare double @llvm.sqrt.f64(double)
declare double @llvm.fabs.f64(double)
define hidden i64 @__verum_hessian_unary(i32 %op, i64 %a, double %x, double %primal) {
  %live = icmp ne i64 %a,0
  br i1 %live,label %dispatch,label %zero
dispatch:
  switch i32 %op,label %missing [i32 0,label %neg i32 1,label %abs i32 2,label %sqrt i32 3,label %exp i32 4,label %log i32 5,label %sin i32 6,label %cos i32 7,label %tan i32 14,label %sinh i32 15,label %cosh i32 16,label %tanh i32 19,label %atanh]
neg: br label %append
abs:
  %defined = fcmp one double %x,0.0
  br i1 %defined,label %abs_sign,label %missing
abs_sign:
  %positive = fcmp ogt double %x,0.0
  %sign = select i1 %positive,double 1.0,double -1.0
  br label %append
sqrt:
  %sr = fdiv double 0.5,%primal
  %sq = fmul double %primal,%primal
  %cube = fmul double %sq,%primal
  %ss = fdiv double -0.25,%cube
  br label %append
exp: br label %append
log:
  %inv = fdiv double 1.0,%x
  %lsq = fmul double %inv,%inv
  %ls = fneg double %lsq
  br label %append
sin:
  %sd = call double @llvm.cos.f64(double %x)
  %sn = fneg double %primal
  br label %append
cos:
  %st = call double @llvm.sin.f64(double %x)
  %cd = fneg double %st
  %cn = fneg double %primal
  br label %append
tan:
  %tsq = fmul double %primal,%primal
  %td = fadd double 1.0,%tsq
  %tw = fmul double 2.0,%primal
  %ts = fmul double %tw,%td
  br label %append
sinh:
  %e0 = call double @llvm.exp.f64(double %x)
  %nx0 = fneg double %x
  %e1 = call double @llvm.exp.f64(double %nx0)
  %co0 = fadd double %e0,%e1
  %shd = fmul double 0.5,%co0
  br label %append
cosh:
  %c0 = call double @llvm.exp.f64(double %x)
  %nx1 = fneg double %x
  %c1 = call double @llvm.exp.f64(double %nx1)
  %sh0 = fsub double %c0,%c1
  %chd = fmul double 0.5,%sh0
  br label %append
tanh:
  %h2 = fmul double %primal,%primal
  %hd = fsub double 1.0,%h2
  %hw = fmul double -2.0,%primal
  %hs = fmul double %hw,%hd
  br label %append
atanh:
  %asq = fmul double %x,%x
  %den = fsub double 1.0,%asq
  %ad = fdiv double 1.0,%den
  %ax = fmul double 2.0,%x
  %ads = fmul double %ad,%ad
  %as = fmul double %ax,%ads
  br label %append
append:
  %ja = phi double [-1.0,%neg],[%sign,%abs_sign],[%sr,%sqrt],[%primal,%exp],[%inv,%log],[%sd,%sin],[%cd,%cos],[%td,%tan],[%shd,%sinh],[%chd,%cosh],[%hd,%tanh],[%ad,%atanh]
  %aa = phi double [0.0,%neg],[0.0,%abs_sign],[%ss,%sqrt],[%primal,%exp],[%ls,%log],[%sn,%sin],[%cn,%cos],[%ts,%tan],[%primal,%sinh],[%primal,%cosh],[%hs,%tanh],[%as,%atanh]
  %id = call i64 @__verum_hessian_append(i64 %a,i64 0,double %ja,double 0.0,double %aa,double 0.0,double 0.0)
  ret i64 %id
zero: ret i64 0
missing: ret i64 -1
}

define hidden void @__verum_hessian_unwind(i64 %saved,ptr %owned_slot) {
  %now = load i64,ptr @__verum_hessian_id
  %open = icmp ne i64 %now,0
  %changed = icmp ne i64 %now,%saved
  %discard = and i1 %open,%changed
  br i1 %discard,label %reset,label %done
reset:
  call void @__verum_hessian_discard()
  %owned = load i64,ptr %owned_slot
  %matches = icmp eq i64 %owned,%now
  br i1 %matches,label %clear,label %done
clear:
  store i64 0,ptr %owned_slot
  br label %done
done: ret void
}

; Finite Float slots occupy the same eight bytes on the selected List ABI.
define hidden i1 @hess_finite(double %value) {
  %bits = bitcast double %value to i64
  %exponent = and i64 %bits,9218868437227405312
  %finite = icmp ne i64 %exponent,9218868437227405312
  ret i1 %finite
}
define internal i1 @hess_finite_list(ptr %owner,i64 %length) {
entry:
  %view = call {i1,ptr,i64} @verum_list_storage_address_checked(ptr %owner,i64 0,i64 %length)
  %ok = extractvalue {i1,ptr,i64} %view,0
  %addr = extractvalue {i1,ptr,i64} %view,1
  br i1 %ok,label %test,label %fail
test:
  %i=phi i64 [0,%entry],[%next,%advance]
  %left=icmp ult i64 %i,%length
  br i1 %left,label %element,label %done
element:
  %slot=getelementptr double,ptr %addr,i64 %i
  %v=load double,ptr %slot
  %valid=call i1 @hess_finite(double %v)
  br i1 %valid,label %advance,label %fail
advance:
  %next=add i64 %i,1
  br label %test
done: ret i1 true
fail: ret i1 false
}
