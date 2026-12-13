; Freestanding scalar VBC math. All arithmetic uses binary64 registers.
; The lowering rounds binary32 inputs and results at the declaration boundary.
define double @verum_exp10(double %x) nounwind memory(none) {
entry:
  %nan = fcmp uno double %x, %x
  br i1 %nan, label %invalid, label %high
invalid:
  ret double 0x7FF8000000000000
high:
  %overflow = fcmp oge double %x, 3.090000e+02
  br i1 %overflow, label %infinity, label %low
infinity:
  ret double 0x7FF0000000000000
low:
  %underflow = fcmp ole double %x, -3.240000e+02
  br i1 %underflow, label %zero, label %reduce
zero:
  ret double 0.0
reduce:
  ; Guard both endpoints and NaN before fptosi. The 41-bit high part of
  ; log10(2) times k is exact for every integer in the reduced range.
  %negative = fcmp olt double %x, 0.0
  %half = select i1 %negative, double -0.5, double 0.5
  %binary = fmul double %x, 0x400A934F0979A371
  %rounded = fadd double %binary, %half
  %k = fptosi double %rounded to i64
  %kd = sitofp i64 %k to double
  %high_part = fmul double %kd, 0x3FD34413509F7000
  %low_part = fmul double %kd, 0x3D43FDE623E2566B
  %delta = fsub double %x, %high_part
  %r = fsub double %delta, %low_part
  %t = fmul double %r, 0x40026BB1BBB55516
  ; Horner evaluation of the same degree-15 polynomial as in the VM.
  %m14 = fmul double 0x3D6AE7F3E733B81F, %t
  %p14 = fadd double %m14, 0x3DA93974A8C07C9D
  %m13 = fmul double %p14, %t
  %p13 = fadd double %m13, 0x3DE6124613A86D09
  %m12 = fmul double %p13, %t
  %p12 = fadd double %m12, 0x3E21EED8EFF8D898
  %m11 = fmul double %p12, %t
  %p11 = fadd double %m11, 0x3E5AE64567F544E4
  %m10 = fmul double %p11, %t
  %p10 = fadd double %m10, 0x3E927E4FB7789F5C
  %m9 = fmul double %p10, %t
  %p9 = fadd double %m9, 0x3EC71DE3A556C734
  %m8 = fmul double %p9, %t
  %p8 = fadd double %m8, 0x3EFA01A01A01A01A
  %m7 = fmul double %p8, %t
  %p7 = fadd double %m7, 0x3F2A01A01A01A01A
  %m6 = fmul double %p7, %t
  %p6 = fadd double %m6, 0x3F56C16C16C16C17
  %m5 = fmul double %p6, %t
  %p5 = fadd double %m5, 0x3F81111111111111
  %m4 = fmul double %p5, %t
  %p4 = fadd double %m4, 0x3FA5555555555555
  %m3 = fmul double %p4, %t
  %p3 = fadd double %m3, 0x3FC5555555555555
  %m2 = fmul double %p3, %t
  %p2 = fadd double %m2, 0x3FE0000000000000
  %m1 = fmul double %p2, %t
  %p1 = fadd double %m1, 0x3FF0000000000000
  %m0 = fmul double %p1, %t
  %p0 = fadd double %m0, 0x3FF0000000000000
  ; Split the scale so each factor is normal, including at the extremes.
  %large = icmp sgt i64 %k, 1023
  %small = icmp slt i64 %k, -1022
  %upper = select i1 %large, i64 1023, i64 %k
  %hi = select i1 %small, i64 -1022, i64 %upper
  %lo = sub i64 %k, %hi
  %hibias = add i64 %hi, 1023
  %lobias = add i64 %lo, 1023
  %hibits = shl i64 %hibias, 52
  %lobits = shl i64 %lobias, 52
  %a = bitcast i64 %hibits to double
  %b = bitcast i64 %lobits to double
  %base = fmul double %p0, %b
  %result = fmul double %base, %a
  ret double %result
}

; Restoring division in exact powers of two. Do not divide x by y: the
; quotient can exceed the exponent range or lose every low bit.
define { double, i64 } @verum_remquo(double %x, double %y) nounwind memory(none) {
entry:
  %xb = bitcast double %x to i64
  %yb = bitcast double %y to i64
  %xm = and i64 %xb, 9223372036854775807
  %ym = and i64 %yb, 9223372036854775807
  %a = bitcast i64 %xm to double
  %b = bitcast i64 %ym to double
  %badx = icmp uge i64 %xm, 9218868437227405312
  %nan = icmp ugt i64 %ym, 9218868437227405312
  %zero = icmp eq i64 %ym, 0
  %bady = or i1 %nan, %zero
  %invalid = or i1 %badx, %bady
  br i1 %invalid, label %domain, label %trivial
domain:
  ret { double, i64 } { double 0x7FF8000000000000, i64 0 }
trivial:
  %infinite = icmp eq i64 %ym, 9218868437227405312
  %zero_x = icmp eq i64 %xm, 0
  %skip = or i1 %infinite, %zero_x
  br i1 %skip, label %unchanged, label %align
unchanged:
  %as_is = insertvalue { double, i64 } zeroinitializer, double %x, 0
  ret { double, i64 } %as_is
align:
  %scale = phi double [ %b, %trivial ], [ %twice, %align ]
  %twice = fadd double %scale, %scale
  %grow = fcmp ole double %twice, %a
  br i1 %grow, label %align, label %divide
divide:
  %d = phi double [ %scale, %align ], [ %half, %next ]
  %r = phi double [ %a, %align ], [ %rest, %next ]
  %q = phi i64 [ 0, %align ], [ %bits, %next ]
  %take = fcmp oge double %r, %d
  %sub = fsub double %r, %d
  %rest = select i1 %take, double %sub, double %r
  %bit = zext i1 %take to i64
  %shift = shl i64 %q, 1
  %quot = or i64 %shift, %bit
  %bits = and i64 %quot, 127
  %done = fcmp oeq double %d, %b
  br i1 %done, label %nearest, label %next
next:
  %half = fmul double %d, 0.5
  br label %divide
nearest:
  ; Comparing with b-rest avoids underflow of b/2. The last selected bit
  ; decides which neighbor is even in a tie.
  %comp = fsub double %b, %rest
  %greater = fcmp ogt double %rest, %comp
  %equal = fcmp oeq double %rest, %comp
  %tie = and i1 %equal, %take
  %up = or i1 %greater, %tie
  %minus = fneg double %comp
  %remainder = select i1 %up, double %minus, double %rest
  %inc = zext i1 %up to i64
  %incremented = add i64 %bits, %inc
  %low = and i64 %incremented, 127
  %negative = icmp slt i64 %xb, 0
  %negated = fneg double %remainder
  %signed_r = select i1 %negative, double %negated, double %remainder
  %sign = xor i64 %xb, %yb
  %negq = icmp slt i64 %sign, 0
  %neg_low = sub i64 0, %low
  %signed_q = select i1 %negq, i64 %neg_low, i64 %low
  %pair = insertvalue { double, i64 } poison, double %signed_r, 0
  %result = insertvalue { double, i64 } %pair, i64 %signed_q, 1
  ret { double, i64 } %result
}
