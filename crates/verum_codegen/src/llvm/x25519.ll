; RFC 7748 section 5. Field elements use 15 little-endian limbs of 17 bits.
; 2^255 = 19 in this field. Even a product of two unreduced sums fits i64:
; each operand limb is below 4 * 2^17 and each sum has at most 15 terms
; scaled by at most 19. All branches and memory indices depend on public sizes.

define internal void @verum_x25519_addsub(ptr %out, ptr %a, ptr %b, i1 %subtract) {
entry:
  br label %limb
limb:
  %i = phi i32 [ 0, %entry ], [ %next, %limb ]
  %ap = getelementptr i64, ptr %a, i32 %i
  %bp = getelementptr i64, ptr %b, i32 %i
  %op = getelementptr i64, ptr %out, i32 %i
  %x = load i64, ptr %ap
  %y = load i64, ptr %bp
  ; Adding twice the modulus keeps each difference nonnegative.
  %low = icmp eq i32 %i, 0
  %bias = select i1 %low, i64 262106, i64 262142
  %plus = add i64 %x, %y
  %biased = add i64 %x, %bias
  %minus = sub i64 %biased, %y
  %v = select i1 %subtract, i64 %minus, i64 %plus
  store i64 %v, ptr %op
  %next = add i32 %i, 1
  %more = icmp ult i32 %next, 15
  br i1 %more, label %limb, label %end
end:
  ret void
}

define internal void @verum_x25519_mul(ptr %out, ptr %a, ptr %b) {
entry:
  ; Accumulate before publishing the result so either operand can alias out.
  %products = alloca [15 x i64], align 8
  br label %coefficient
coefficient:
  %i = phi i32 [ 0, %entry ], [ %inext, %save ]
  br label %term
term:
  %j = phi i32 [ 0, %coefficient ], [ %jnext, %term ]
  %sum = phi i64 [ 0, %coefficient ], [ %added, %term ]
  %k = sub i32 %i, %j
  %wrap = icmp slt i32 %k, 0
  %wrapped = add i32 %k, 15
  %index = select i1 %wrap, i32 %wrapped, i32 %k
  %factor = select i1 %wrap, i64 19, i64 1
  %ap = getelementptr i64, ptr %a, i32 %j
  %bp = getelementptr i64, ptr %b, i32 %index
  %x = load i64, ptr %ap
  %y = load i64, ptr %bp
  %xy = mul i64 %x, %y
  %folded = mul i64 %xy, %factor
  %added = add i64 %sum, %folded
  %jnext = add i32 %j, 1
  %more_terms = icmp ult i32 %jnext, 15
  br i1 %more_terms, label %term, label %save
save:
  %p = getelementptr i64, ptr %products, i32 %i
  store i64 %added, ptr %p
  %inext = add i32 %i, 1
  %more_products = icmp ult i32 %inext, 15
  br i1 %more_products, label %coefficient, label %pass
pass:
  %round = phi i32 [ 0, %save ], [ %rnext, %fold ]
  br label %propagate
propagate:
  %digit = phi i32 [ 0, %pass ], [ %dnext, %propagate ]
  %carry = phi i64 [ 0, %pass ], [ %high, %propagate ]
  %slot = getelementptr i64, ptr %products, i32 %digit
  %word = load i64, ptr %slot
  %total = add i64 %word, %carry
  %lo = and i64 %total, 131071
  %high = lshr i64 %total, 17
  store i64 %lo, ptr %slot
  %dnext = add i32 %digit, 1
  %more_digits = icmp ult i32 %dnext, 15
  br i1 %more_digits, label %propagate, label %fold
fold:
  %first = load i64, ptr %products
  %excess = mul i64 %high, 19
  %head = add i64 %first, %excess
  store i64 %head, ptr %products
  ; The first pass reduces the full product. A subsequent top carry is at
  ; most one; if it occurs, its carry chain has cleared the remaining limbs.
  %rnext = add i32 %round, 1
  %more_passes = icmp ult i32 %rnext, 3
  br i1 %more_passes, label %pass, label %copy
copy:
  %ci = phi i32 [ 0, %fold ], [ %cnext, %copy ]
  %source = getelementptr i64, ptr %products, i32 %ci
  %target = getelementptr i64, ptr %out, i32 %ci
  %value = load i64, ptr %source
  store i64 %value, ptr %target
  %cnext = add i32 %ci, 1
  %more_copy = icmp ult i32 %cnext, 15
  br i1 %more_copy, label %copy, label %end
end:
  ret void
}

define internal void @verum_x25519_swap(ptr %a, ptr %b, i64 %mask) {
entry:
  br label %limb
limb:
  %i = phi i32 [ 0, %entry ], [ %next, %limb ]
  %ap = getelementptr i64, ptr %a, i32 %i
  %bp = getelementptr i64, ptr %b, i32 %i
  %x = load i64, ptr %ap
  %y = load i64, ptr %bp
  %different = xor i64 %x, %y
  %exchange = and i64 %different, %mask
  %a1 = xor i64 %x, %exchange
  %b1 = xor i64 %y, %exchange
  store i64 %a1, ptr %ap
  store i64 %b1, ptr %bp
  %next = add i32 %i, 1
  %more = icmp ult i32 %next, 15
  br i1 %more, label %limb, label %end
end:
  ret void
}

define internal i64 @verum_x25519_bit(ptr %bytes, i32 %bit) {
  %index = lshr i32 %bit, 3
  %p = getelementptr i8, ptr %bytes, i32 %index
  %v = load i8, ptr %p, align 1
  %shift = and i32 %bit, 7
  %amount = trunc i32 %shift to i8
  %word = lshr i8 %v, %amount
  %one = and i8 %word, 1
  %value = zext i8 %one to i64
  ret i64 %value
}

define internal void @verum_x25519_encode(ptr %out, ptr %a) {
entry:
  %reduced = alloca [15 x i64], align 8
  br label %reduce
reduce:
  ; Subtract p if and only if a + 19 carries out of bit 254.
  %i = phi i32 [ 0, %entry ], [ %next, %reduce ]
  %carry = phi i64 [ 19, %entry ], [ %high, %reduce ]
  %ap = getelementptr i64, ptr %a, i32 %i
  %rp = getelementptr i64, ptr %reduced, i32 %i
  %v = load i64, ptr %ap
  %word = add i64 %v, %carry
  %lo = and i64 %word, 131071
  %high = lshr i64 %word, 17
  store i64 %lo, ptr %rp
  %next = add i32 %i, 1
  %more = icmp ult i32 %next, 15
  br i1 %more, label %reduce, label %choose
choose:
  %mask = sub i64 0, %high
  call void @verum_x25519_swap(ptr %a, ptr %reduced, i64 %mask)
  br label %byte
byte:
  %n = phi i32 [ 0, %choose ], [ %nnext, %write ]
  br label %bit
bit:
  %j = phi i32 [ 0, %byte ], [ %jnext, %bit ]
  %acc = phi i8 [ 0, %byte ], [ %merged, %bit ]
  %offset = shl i32 %n, 3
  %index = add i32 %offset, %j
  %last = icmp eq i32 %index, 255
  %bounded = select i1 %last, i32 0, i32 %index
  %limb = udiv i32 %bounded, 17
  %shift = urem i32 %bounded, 17
  %p = getelementptr i64, ptr %a, i32 %limb
  %digit = load i64, ptr %p
  %amount = zext i32 %shift to i64
  %bits = lshr i64 %digit, %amount
  %one = and i64 %bits, 1
  %b = trunc i64 %one to i8
  %kept = select i1 %last, i8 0, i8 %b
  %place = trunc i32 %j to i8
  %positioned = shl i8 %kept, %place
  %merged = or i8 %acc, %positioned
  %jnext = add i32 %j, 1
  %more_bits = icmp ult i32 %jnext, 8
  br i1 %more_bits, label %bit, label %write
write:
  %dest = getelementptr i8, ptr %out, i32 %n
  store i8 %merged, ptr %dest, align 1
  %nnext = add i32 %n, 1
  %more_bytes = icmp ult i32 %nnext, 32
  br i1 %more_bytes, label %byte, label %end
end:
  ret void
}

@verum_x25519_a24 = private constant [15 x i64] [i64 121665, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0]

define internal void @verum_x25519(ptr %out, ptr %scalar, ptr %point) {
entry:
  %u = alloca [15 x i64], align 8
  %x2 = alloca [15 x i64], align 8
  %z2 = alloca [15 x i64], align 8
  %x3 = alloca [15 x i64], align 8
  %z3 = alloca [15 x i64], align 8
  %a = alloca [15 x i64], align 8
  %b = alloca [15 x i64], align 8
  %aa = alloca [15 x i64], align 8
  %bb = alloca [15 x i64], align 8
  %c = alloca [15 x i64], align 8
  %d = alloca [15 x i64], align 8
  %da = alloca [15 x i64], align 8
  %cb = alloca [15 x i64], align 8
  %e = alloca [15 x i64], align 8
  br label %limb
limb:
  %i = phi i32 [ 0, %entry ], [ %inext, %initialize ]
  br label %unpack
unpack:
  ; Reading 255 little-endian bits masks the unused high bit of the point.
  %j = phi i32 [ 0, %limb ], [ %jnext, %unpack ]
  %acc = phi i64 [ 0, %limb ], [ %merged, %unpack ]
  %offset = mul i32 %i, 17
  %index = add i32 %offset, %j
  %one = call i64 @verum_x25519_bit(ptr %point, i32 %index)
  %shift = zext i32 %j to i64
  %placed = shl i64 %one, %shift
  %merged = or i64 %acc, %placed
  %jnext = add i32 %j, 1
  %more_bits = icmp ult i32 %jnext, 17
  br i1 %more_bits, label %unpack, label %initialize
initialize:
  %first = icmp eq i32 %i, 0
  %unit = zext i1 %first to i64
  %up = getelementptr i64, ptr %u, i32 %i
  %xp = getelementptr i64, ptr %x2, i32 %i
  %zp = getelementptr i64, ptr %z2, i32 %i
  %xq = getelementptr i64, ptr %x3, i32 %i
  %zq = getelementptr i64, ptr %z3, i32 %i
  store i64 %merged, ptr %up
  store i64 %unit, ptr %xp
  store i64 0, ptr %zp
  store i64 %merged, ptr %xq
  store i64 %unit, ptr %zq
  %inext = add i32 %i, 1
  %more_limbs = icmp ult i32 %inext, 15
  br i1 %more_limbs, label %limb, label %ladder
ladder:
  %t = phi i32 [ 254, %initialize ], [ %prev, %ladder ]
  %last_bit = phi i64 [ 0, %initialize ], [ %k, %ladder ]
  %raw = call i64 @verum_x25519_bit(ptr %scalar, i32 %t)
  %top = icmp eq i32 %t, 254
  %low = icmp ult i32 %t, 3
  %with_top = select i1 %top, i64 1, i64 %raw
  %k = select i1 %low, i64 0, i64 %with_top
  %change = xor i64 %k, %last_bit
  %mask = sub i64 0, %change
  call void @verum_x25519_swap(ptr %x2, ptr %x3, i64 %mask)
  call void @verum_x25519_swap(ptr %z2, ptr %z3, i64 %mask)
  call void @verum_x25519_addsub(ptr %a, ptr %x2, ptr %z2, i1 false)
  call void @verum_x25519_mul(ptr %aa, ptr %a, ptr %a)
  call void @verum_x25519_addsub(ptr %b, ptr %x2, ptr %z2, i1 true)
  call void @verum_x25519_mul(ptr %bb, ptr %b, ptr %b)
  call void @verum_x25519_addsub(ptr %e, ptr %aa, ptr %bb, i1 true)
  call void @verum_x25519_addsub(ptr %c, ptr %x3, ptr %z3, i1 false)
  call void @verum_x25519_addsub(ptr %d, ptr %x3, ptr %z3, i1 true)
  call void @verum_x25519_mul(ptr %da, ptr %d, ptr %a)
  call void @verum_x25519_mul(ptr %cb, ptr %c, ptr %b)
  call void @verum_x25519_addsub(ptr %c, ptr %da, ptr %cb, i1 false)
  call void @verum_x25519_mul(ptr %x3, ptr %c, ptr %c)
  call void @verum_x25519_addsub(ptr %d, ptr %da, ptr %cb, i1 true)
  call void @verum_x25519_mul(ptr %z3, ptr %d, ptr %d)
  call void @verum_x25519_mul(ptr %z3, ptr %u, ptr %z3)
  call void @verum_x25519_mul(ptr %x2, ptr %aa, ptr %bb)
  call void @verum_x25519_mul(ptr %c, ptr @verum_x25519_a24, ptr %e)
  call void @verum_x25519_addsub(ptr %d, ptr %aa, ptr %c, i1 false)
  call void @verum_x25519_mul(ptr %z2, ptr %e, ptr %d)
  %prev = sub i32 %t, 1
  %more_rounds = icmp ne i32 %t, 0
  br i1 %more_rounds, label %ladder, label %inverse_start
inverse_start:
  ; Clamping makes the last scalar bit zero, so the final swap is the identity.
  ; z^(p-2) starts at one, held in c. The public exponent has zero bits 4 and 2.
  store [15 x i64] zeroinitializer, ptr %c
  store i64 1, ptr %c
  br label %inverse
inverse:
  %bit = phi i32 [ 254, %inverse_start ], [ %prior, %next_bit ]
  call void @verum_x25519_mul(ptr %c, ptr %c, ptr %c)
  %is_two = icmp eq i32 %bit, 2
  %is_four = icmp eq i32 %bit, 4
  %skip = or i1 %is_two, %is_four
  br i1 %skip, label %next_bit, label %multiply
multiply:
  call void @verum_x25519_mul(ptr %c, ptr %c, ptr %z2)
  br label %next_bit
next_bit:
  %prior = sub i32 %bit, 1
  %more_inverse = icmp ne i32 %bit, 0
  br i1 %more_inverse, label %inverse, label %finish
finish:
  call void @verum_x25519_mul(ptr %a, ptr %x2, ptr %c)
  call void @verum_x25519_encode(ptr %out, ptr %a)
  ret void
}

; Value operands occupy private, fixed-size slots for this invocation.
define hidden void @verum_x25519_value(ptr %out, [32 x i8] %scalar, [32 x i8] %point) {
entry:
  %s = alloca [32 x i8], align 1
  %u = alloca [32 x i8], align 1
  store [32 x i8] %scalar, ptr %s, align 1
  store [32 x i8] %point, ptr %u, align 1
  call void @verum_x25519(ptr %out, ptr %s, ptr %u)
  ret void
}
