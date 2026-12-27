import BtcLean.Impl.ISA.X86.Machine
import BtcLean.Impl.ISA.X86.Wide.Decode
import BtcLean.Impl.ISA.X86.Wide.Status

/-!
  # The effect of the x86-64 instructions of block validation

  The machine has the state of the first x86-64 model. An operand of `n` bits
  is a `BitVec n`. A result of 32 bits clears the high half of its register,
  and a result of 8 or 16 bits keeps the other bits.

  A result of `none` means that the model says nothing: the processor would
  raise an exception, a flag is open that the instruction reads, or the manual
  leaves the result open. The manual leaves the overflow flag open after a
  shift by more than one place. The model gives SAR a cleared overflow flag in
  all cases, as the processors do. BSF and BSR keep their destination if the
  source is zero, which holds for operands of 64 bits.

  A LOCK prefix changes nothing on a single processor. The operations on
  doubles are those of `Float`. Proofs know nothing about their results.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)

/-- The address of a memory operand. -/
def location (s : State) : Operand → Word
  | .rip d => s.pc + d
  | .mem f b i k d => addressOf s f b i k d
  | _ => 0

/-- The value of an operand of `n` bits. At eight bits the registers 16 to 19
are the second bytes of the registers 0 to 3. -/
def read (s : State) (n : Nat) : Operand → BitVec n
  | .reg i =>
    if n = 8 ∧ 16 ≤ i then (s.regs (i - 16) >>> 8).setWidth n else (s.regs i).setWidth n
  | .imm v => v.setWidth n
  | .rip d => (readLE s.mem (s.pc + d) (n / 8)).setWidth n
  | .mem f b i k d => (readLE s.mem (addressOf s f b i k d) (n / 8)).setWidth n

/-- A register after a write of `n` bits to its low end. -/
def blend (n : Nat) (old : Word) (v : BitVec n) : Word :=
  if 32 ≤ n then v.setWidth 64 else old &&& ~~~(BitVec.allOnes n).setWidth 64 ||| v.setWidth 64

/-- The registers after a write of `n` bits. -/
def putReg (r : Nat → Word) (n i : Nat) (v : BitVec n) : Nat → Word :=
  if n = 8 ∧ 16 ≤ i then
    put r (i - 16) (r (i - 16) &&& ~~~0xff00#64 ||| v.setWidth 64 <<< 8)
  else put r i (blend n (r i) v)

/-- Write an operand of `n` bits. No instruction has an immediate destination. -/
def write (s : State) (n : Nat) (dst : Operand) (v : BitVec n) : State :=
  match dst with
  | .reg i => { s with regs := putReg s.regs n i v }
  | .imm _ => s
  | .rip d => { s with mem := storeLE (n / 8) s.mem (s.pc + d) (v.setWidth 64) }
  | .mem f b i k d =>
    { s with mem := storeLE (n / 8) s.mem (addressOf s f b i k d) (v.setWidth 64) }

/-- Write a result together with its flags. -/
def finish (s : State) (n : Nat) (dst : Operand) (v : BitVec n) (f : Flags) : State :=
  write { s with flags := f } n dst v

/-- A carry as a number. -/
def bit (n : Nat) (c : Bool) : BitVec n := if c then 1 else 0

/-- A two-operand operation. The carry is read only by ADC and SBB. -/
def alu (s : State) (n : Nat) (dst : Operand) (x y : BitVec n) : Alu → Option State
  | .add => some (finish s n dst (x + y) (plus x y false))
  | .or => some (finish s n dst (x ||| y) (bits (x ||| y)))
  | .adc => s.flags.below.map fun c => finish s n dst (x + y + bit n c) (plus x y c)
  | .sbb => s.flags.below.map fun c => finish s n dst (x - y - bit n c) (borrow x y c)
  | .and => some (finish s n dst (x &&& y) (bits (x &&& y)))
  | .sub => some (finish s n dst (x - y) (minus x y))
  | .xor => some (finish s n dst (x ^^^ y) (bits (x ^^^ y)))
  | .cmp => some { s with flags := minus x y }

/-- The high half of an unsigned product. -/
def highPart {n : Nat} (x y : BitVec n) : BitVec n := BitVec.ofNat n (x.toNat * y.toNat / 2 ^ n)

/-- The high half of a signed product. -/
def signedHighPart {n : Nat} (x y : BitVec n) : BitVec n :=
  BitVec.ofInt n (x.toInt * y.toInt / 2 ^ n)

/-- The unsigned number of two registers. -/
def joined {n : Nat} (high low : BitVec n) : Nat := high.toNat * 2 ^ n + low.toNat

/-- The signed number of two registers. -/
def signedJoined {n : Nat} (high low : BitVec n) : Int := high.toInt * 2 ^ n + low.toNat

/-- The number is in the range of signed integers of `n` bits. -/
def Fits (n : Nat) (v : Int) : Prop := -2 ^ (n - 1) ≤ v ∧ v < 2 ^ (n - 1)

/-- A decision for `Fits`. -/
instance instDecidableFits (n : Nat) (v : Int) : Decidable (Fits n v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Write RAX and RDX. -/
def writePair (s : State) (n : Nat) (low high : BitVec n) (f : Flags) : State :=
  finish (write s n (.reg 0) low) n (.reg 2) high f

/-- Divide the number in two registers by `d`. The result is the quotient and
the remainder. A quotient that does not fit raises an exception. -/
def quotients {n : Nat} (signed : Bool) (high low d : BitVec n) :
    Option (BitVec n × BitVec n) :=
  if signed then
    let v := signedJoined high low
    if d ≠ 0 ∧ Fits n (v.tdiv d.toInt) then
      some (BitVec.ofInt n (v.tdiv d.toInt), BitVec.ofInt n (v.tmod d.toInt))
    else none
  else
    let v := joined high low
    if d ≠ 0 ∧ v / d.toNat < 2 ^ n then
      some (BitVec.ofNat n (v / d.toNat), BitVec.ofNat n (v % d.toNat))
    else none

/-- The number of places of a shift. -/
def places (s : State) (n : Nat) : Option Nat → Nat
  | some k => k
  | none => (s.regs 1).toNat % (if n = 64 then 64 else 32)

/-- Flags with a new carry and the zero flag of a result. -/
def shifted {n : Nat} (c : Bool) (r : BitVec n) : Flags := .tested c (some (r == 0))

/-- INC and DEC keep the carry and set the zero flag. -/
def counted {n : Nat} (f : Flags) (r : BitVec n) : Flags :=
  match f.below with
  | some c => shifted c r
  | none => .shift (r.setWidth 64)

/-- A shift or rotation by `k` places. A shift by zero keeps the flags. -/
def turn (s : State) (n : Nat) (dst : Operand) (x : BitVec n) (k : Nat) : Turn → Option State
  | .shl =>
    let r := x <<< k
    some (finish s n dst r (if k = 0 then s.flags else shifted (x.getLsbD (n - k)) r))
  | .shr =>
    let r := x >>> k
    some (finish s n dst r (if k = 0 then s.flags else shifted (x.getLsbD (k - 1)) r))
  | .sar =>
    let r := x.sshiftRight k
    some (finish s n dst r (if k = 0 then s.flags else
      (Status.mk (x.getLsbD (k - 1)) (r == 0) (decide (r.toInt < 0)) false).record))
  | .rol =>
    let r := x.rotateLeft k
    some (finish s n dst r (if k = 0 then s.flags else .tested (r.getLsbD 0) s.flags.zero))
  | .ror =>
    let r := x.rotateRight k
    some (finish s n dst r (if k = 0 then s.flags else .tested (r.getLsbD (n - 1)) s.flags.zero))
  | .rcl => s.flags.below.map fun c =>
    finish s n dst (x <<< 1 ||| bit n c) (.tested (x.getLsbD (n - 1)) s.flags.zero)
  | .rcr => s.flags.below.map fun c =>
    finish s n dst (x >>> 1 ||| bit n c <<< (n - 1)) (.tested (x.getLsbD 0) s.flags.zero)

/-- A shift that fills up from the register value `y`. -/
def double (s : State) (left : Bool) (n : Nat) (dst : Operand) (x y : BitVec n) (k : Nat) :
    State :=
  let r := if left then x <<< k ||| y >>> (n - k) else x >>> k ||| y <<< (n - k)
  finish s n dst r
    (if k = 0 then s.flags else shifted (x.getLsbD (if left then n - k else k - 1)) r)

/-- The number of the highest bit that is set. -/
def highest {n : Nat} (x : BitVec n) : Nat := x.toNat.log2

/-- The number of the lowest bit that is set. -/
def lowest {n : Nat} (x : BitVec n) : Nat := (x &&& -x).toNat.log2

/-- A bit scan. The zero flag tells whether the source is zero. -/
def scan (s : State) (n dst : Nat) (x : BitVec n) (at_ : Nat) : Option State :=
  if x = 0 then
    if n = 64 then some { s with flags := .shift 0 } else none
  else some (finish s n (.reg dst) (BitVec.ofNat n at_) (.shift 1))

/-- The four bytes in the opposite order. -/
def swap32 (x : BitVec 32) : BitVec 32 :=
  x <<< 24 ||| (x &&& 0xff00) <<< 8 ||| (x >>> 8 &&& 0xff00) ||| x >>> 24

/-- The bytes in the opposite order. -/
def swap (n : Nat) (x : BitVec n) : BitVec n :=
  if n = 64 then
    ((swap32 (x.setWidth 32)).setWidth 64 <<< 32 |||
      (swap32 ((x >>> 32).setWidth 32)).setWidth 64).setWidth n
  else (swap32 (x.setWidth 32)).setWidth n

/-- Push a word. -/
def pushed (s : State) (v : Word) : State :=
  { s with regs := put s.regs 4 (s.regs 4 - 8), mem := storeLE 8 s.mem (s.regs 4 - 8) v }

/-- The two halves of a vector operand. -/
def halves (s : State) : Operand → Word × Word
  | .reg i => (s.regs (low i), s.regs (low i + 1))
  | a => (readLE s.mem (location s a) 8, readLE s.mem (location s a + 8) 8)

/-- Write both halves of a vector register. -/
def putHalves (r : Nat → Word) (i : Nat) (v : Word × Word) : Nat → Word :=
  put (put r (low i) v.1) (low i + 1) v.2

/-- Two lanes of 32 bits. -/
def twin (a b : BitVec 32) : Word := a.setWidth 64 ||| b.setWidth 64 <<< 32

/-- The low lane of a word. -/
def lane0 (x : Word) : BitVec 32 := x.setWidth 32

/-- The high lane of a word. -/
def lane1 (x : Word) : BitVec 32 := (x >>> 32).setWidth 32

/-- An operation on each lane of 32 bits. -/
def perLane (f : BitVec 32 → BitVec 32 → BitVec 32) (x y : Word × Word) : Word × Word :=
  (twin (f (lane0 x.1) (lane0 y.1)) (f (lane1 x.1) (lane1 y.1)),
    twin (f (lane0 x.2) (lane0 y.2)) (f (lane1 x.2) (lane1 y.2)))

/-- An operation on the lanes of two vectors. -/
def Lanes.apply (x y : Word × Word) : Lanes → Word × Word
  | .and => (x.1 &&& y.1, x.2 &&& y.2)
  | .andNot => (~~~x.1 &&& y.1, ~~~x.2 &&& y.2)
  | .or => (x.1 ||| y.1, x.2 ||| y.2)
  | .xor => (x.1 ^^^ y.1, x.2 ^^^ y.2)
  | .addD => perLane (· + ·) x y
  | .addQ => (x.1 + y.1, x.2 + y.2)
  | .subD => perLane (· - ·) x y
  | .subQ => (x.1 - y.1, x.2 - y.2)
  | .equalD => perLane (fun a b => if a = b then -1 else 0) x y
  | .lowD => (twin (lane0 x.1) (lane0 y.1), twin (lane1 x.1) (lane1 y.1))
  | .highD => (twin (lane0 x.2) (lane0 y.2), twin (lane1 x.2) (lane1 y.2))
  | .lowQ => (x.1, y.1)
  | .highQ => (x.2, y.2)

/-- Shift a word, or its two lanes of 32 bits. -/
def shiftLane (left : Bool) (n k : Nat) (x : Word) : Word :=
  if n = 64 then if left then x <<< k else x >>> k
  else if left then twin (lane0 x <<< k) (lane1 x <<< k)
  else twin (lane0 x >>> k) (lane1 x >>> k)

/-- Shift 128 bits by `k` bytes. -/
def shiftBytes (left : Bool) (k : Nat) (x : Word × Word) : Word × Word :=
  let bits := 8 * k
  if left then (x.1 <<< bits, x.2 <<< bits ||| x.1 >>> (64 - bits) ||| x.1 <<< (bits - 64))
  else (x.1 >>> bits ||| x.2 <<< (64 - bits) ||| x.2 >>> (bits - 64), x.2 >>> bits)

/-- The lane of 32 bits with the given number. -/
def laneAt (x : Word × Word) (i : Nat) : BitVec 32 :=
  match i with
  | 0 => lane0 x.1
  | 1 => lane1 x.1
  | 2 => lane0 x.2
  | _ => lane1 x.2

/-- A double given by its bits. -/
def double? (x : Word) : Float := Float.ofBits (UInt64.ofBitVec x)

/-- The bits of a double. -/
def bitsOf (x : Float) : Word := x.toBits.toBitVec

/-- The sum, difference, product or quotient of two doubles. The bits of a
result that is not a number are not modelled. -/
def Real.apply (x y : Word) (op : Real) : Option Word :=
  let z := match op with
    | .add => double? x + double? y
    | .mul => double? x * double? y
    | .sub => double? x - double? y
    | .div => double? x / double? y
  if z.isNaN then none else some (bitsOf z)

/-- The conversion of a double to an integer of `n` bits. A value outside the
range gives the smallest integer. -/
def truncated (n : Nat) (x : Float) : BitVec n :=
  if n = 64 then
    if x < 9223372036854775808 ∧ -9223372036854775808 ≤ x then x.toInt64.toBitVec.setWidth n
    else BitVec.intMin n
  else if x < 2147483648 ∧ -2147483649 < x then x.toInt64.toBitVec.setWidth n
  else BitVec.intMin n

/-- The state after a repeated store of elements of `k` bytes. -/
def filled (s : State) (k : Nat) (mem : Memory) : Option State :=
  if s.directionFlag = false then
    some { s with
      regs := put (put s.regs 1 0) 7 (s.regs 7 + BitVec.ofNat 64 (k * (s.regs 1).toNat)), mem }
  else none

/-- The state after a repeated copy of words between separate ranges. -/
def copied (s : State) : Option State :=
  let count := (s.regs 1).toNat
  let step := BitVec.ofNat 64 (8 * count)
  if s.directionFlag = false ∧ SeparateWords (s.regs 6) (s.regs 7) count then
    some { s with
      regs := put (put (put s.regs 1 0) 6 (s.regs 6 + step)) 7 (s.regs 7 + step)
      mem := copyWords s.mem (s.regs 6) (s.regs 7) count }
  else none

/-- Execute one instruction of `len` bytes. A memory operand relative to the
program counter starts at the next instruction. -/
def execute (op : Instruction) (len : Nat) (s : State) : Option State :=
  let next := s.pc + BitVec.ofNat 64 len
  let s := { s with pc := next }
  match op with
  | .nop => some s
  | .alu op n d a => alu s n d (read s n d) (read s n a) op
  | .test n a b => some { s with flags := bits (read s n a &&& read s n b) }
  | .not n d => some (write s n d (~~~read s n d))
  | .neg n d => some (finish s n d (-read s n d) (minus 0 (read s n d)))
  | .inc n d => some (finish s n d (read s n d + 1) (counted s.flags (read s n d + 1)))
  | .dec n d => some (finish s n d (read s n d - 1) (counted s.flags (read s n d - 1)))
  | .mov n d a => some (write s n d (read s n a))
  | .extend signed m n d a =>
    let x := read s m a
    some (write s n (.reg d) (if signed then x.signExtend n else x.setWidth n))
  | .lea n d a => some (write s n (.reg d) ((location s a).setWidth n))
  | .setcc cc d => (s.flags.test cc).map fun c => write s 8 d (bit 8 c)
  | .cmov cc n d a => (s.flags.test cc).map fun c =>
    write s n (.reg d) (if c then read s n a else read s n (.reg d))
  | .mul signed n a =>
    let x := read s n (.reg 0)
    let y := read s n a
    let high := if signed then signedHighPart x y else highPart x y
    let c := if signed then decide ((x * y).toInt ≠ x.toInt * y.toInt)
      else decide (2 ^ n ≤ x.toNat * y.toNat)
    some (writePair s n (x * y) high (.bit c))
  | .imul n d a b =>
    let x := read s n a
    let y := read s n b
    some (finish s n (.reg d) (x * y) (.bit (decide ((x * y).toInt ≠ x.toInt * y.toInt))))
  | .div signed n a =>
    (quotients signed (read s n (.reg 2)) (read s n (.reg 0)) (read s n a)).map fun v =>
      writePair s n v.1 v.2 .unknown
  | .signs n => some (write s n (.reg 2) (if (read s n (.reg 0)).toInt < 0 then -1 else 0))
  | .turn op n d k => turn s n d (read s n d) (places s n k) op
  | .double left n d r k => some (double s left n d (read s n d) (read s n (.reg r)) (places s n k))
  | .bt n a i =>
    let k := (read s n i).toNat % n
    some { s with flags := .tested ((read s n a).getLsbD k) s.flags.zero }
  | .bts n d i =>
    let k := (read s n i).toNat % n
    let x := read s n d
    some (finish s n d (x ||| 1#n <<< k) (.tested (x.getLsbD k) s.flags.zero))
  | .btr n d i =>
    let k := (read s n i).toNat % n
    let x := read s n d
    some (finish s n d (x &&& ~~~(1#n <<< k)) (.tested (x.getLsbD k) s.flags.zero))
  | .btc n d i =>
    let k := (read s n i).toNat % n
    let x := read s n d
    some (finish s n d (x ^^^ 1#n <<< k) (.tested (x.getLsbD k) s.flags.zero))
  | .bsf n d a => scan s n d (read s n a) (lowest (read s n a))
  | .bsr n d a => scan s n d (read s n a) (highest (read s n a))
  | .tzcnt n d a =>
    let x := read s n a
    if x = 0 then none
    else some (finish s n (.reg d) (BitVec.ofNat n (lowest x)) .unknown)
  | .bswap n d => some (write s n (.reg d) (swap n (read s n (.reg d))))
  | .xchg n d r =>
    let x := read s n d
    let y := read s n (.reg r)
    some (write (write s n d y) n (.reg r) x)
  | .xadd n d r =>
    let x := read s n d
    let y := read s n (.reg r)
    let f := plus x y false
    -- The address of an operand in memory uses the old registers.
    some (if inMemory d then finish (write s n d (x + y)) n (.reg r) x f
      else finish (write s n (.reg r) x) n d (x + y) f)
  | .cmpxchg n d r =>
    let x := read s n d
    let old := read s n (.reg 0)
    let t := { s with flags := minus old x }
    some (if old = x then write t n d (read s n (.reg r)) else write t n (.reg 0) x)
  | .push a => some (pushed s (read s 64 a))
  | .pop d =>
    some { s with regs := put (put s.regs 4 (s.regs 4 + 8)) d (readLE s.mem (s.regs 4) 8) }
  | .leave =>
    some { s with regs := put (put s.regs 4 (s.regs 5 + 8)) 5 (readLE s.mem (s.regs 5) 8) }
  | .jcc cc d => (s.flags.test cc).map fun c => { s with pc := if c then next + d else next }
  | .jmp d => some { s with pc := next + d }
  | .jump a => some { s with pc := read s 64 a }
  | .call d => some { pushed s next with pc := next + d }
  | .invoke a => some { pushed s next with pc := read s 64 a }
  | .ret => some { s with pc := readLE s.mem (s.regs 4) 8, regs := put s.regs 4 (s.regs 4 + 8) }
  | .repStosq => filled s 8 (repeatWord s.mem (s.regs 7) (s.regs 1).toNat (s.regs 0))
  | .repStosd => filled s 4 (repeatDword s.mem (s.regs 7) (s.regs 1).toNat (s.regs 0))
  | .repMovsq => copied s
  | .move _ d a =>
    let v := halves s a
    match d with
    | .reg i => some { s with regs := putHalves s.regs i v }
    | .imm _ => none
    | _ => some { s with
        mem := storeLE 8 (storeLE 8 s.mem (location s d) v.1) (location s d + 8) v.2 }
  | .load n d a => some { s with regs := putHalves s.regs d ((read s n a).setWidth 64, 0) }
  | .store n d r => some (write s n d ((s.regs (low r)).setWidth n))
  | .merge d r => some { s with regs := put s.regs (low d) (s.regs (low r)) }
  | .half high d a =>
    let v := match a with
      | .reg i => if high then s.regs (low i) else s.regs (low i + 1)
      | _ => readLE s.mem (location s a) 8
    some { s with regs := put s.regs (if high then low d + 1 else low d) v }
  | .storeHalf high d r => some (write s 64 d (s.regs (if high then low r + 1 else low r)))
  | .lanes op d a =>
    some { s with regs := putHalves s.regs d (op.apply (halves s (.reg d)) (halves s a)) }
  | .shiftLanes left n d k =>
    let v := halves s (.reg d)
    some { s with regs := putHalves s.regs d (shiftLane left n k v.1, shiftLane left n k v.2) }
  | .shiftBytes left d k =>
    some { s with regs := putHalves s.regs d (shiftBytes left k (halves s (.reg d))) }
  | .shuffle d a k =>
    let v := halves s a
    some { s with
      regs := putHalves s.regs d (twin (laneAt v (k % 4)) (laneAt v (k / 4 % 4)),
        twin (laneAt v (k / 16 % 4)) (laneAt v (k / 64 % 4))) }
  | .shufpd d a k =>
    let x := halves s (.reg d)
    let y := halves s a
    some { s with
      regs := putHalves s.regs d
        (if k % 2 = 0 then x.1 else x.2, if k / 2 % 2 = 0 then y.1 else y.2) }
  | .real op d a =>
    let y := match a with | .reg i => s.regs (low i) | _ => readLE s.mem (location s a) 8
    (op.apply (s.regs (low d)) y).map fun z => { s with regs := put s.regs (low d) z }
  | .toReal n d a =>
    let x := Int64.ofBitVec ((read s n a).signExtend 64)
    some { s with regs := put s.regs (low d) (bitsOf x.toFloat) }
  | .ofReal n d a =>
    let x := match a with | .reg i => s.regs (low i) | _ => readLE s.mem (location s a) 8
    some (write s n (.reg d) (truncated n (double? x)))
  | .compareReal i a =>
    let x := double? (s.regs (low i))
    let y := double? (match a with | .reg i => s.regs (low i) | _ => readLE s.mem (location s a) 8)
    let open_ := x.isNaN || y.isNaN
    some { s with flags := .tested (open_ || x < y) (some (open_ || x == y)) }

end BtcLean.Impl.ISA.X86.Wide
