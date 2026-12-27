import BtcLean.Impl.ISA.Symbolic.Number
import BtcLean.Impl.ISA.Symbolic.Words

/-!
  # Copied and cleared ranges

  The C library copies and fills byte ranges. Afterwards the program reads
  them in words of another size.

  Checked claims:
  * A read of a copied range gives the bytes of its source.
  * A read of a cleared range gives zero.
  * A copied number keeps its value.
  * A word whose bytes were copied one by one is the word of the source.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)

/-- The `n` bytes at `dst` in `heap` are those at `src` in `m`. -/
def Copy (m heap : Memory) (dst src : Word) (n : Nat) : Prop :=
  ∀ i < n, heap (dst + BitVec.ofNat 64 i) = m (src + BitVec.ofNat 64 i)

/-- The `n` bytes at `dst` are zero. -/
def Zeros (heap : Memory) (dst : Word) (n : Nat) : Prop :=
  ∀ i < n, heap (dst + BitVec.ofNat 64 i) = 0

variable {m heap : Memory} {dst src x o o' a : Word} {n w d : Nat}

private theorem shift (ha : At x o a) (hb : At x o' dst) (i : Nat) :
    a + BitVec.ofNat 64 i = dst + BitVec.ofNat 64 ((o - o').toNat + i) := by
  rw [show a = x + o from ha, show dst = x + o' from hb, BitVec.ofNat_add, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, ← BitVec.add_assoc, BitVec.add_assoc x o', BitVec.add_comm o',
    BitVec.sub_add_cancel]

private theorem read_bytes {b : Word} (h : ∀ i < w, heap (a + BitVec.ofNat 64 i) =
    m (b + BitVec.ofNat 64 i)) : readLE heap a w = readLE m b w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [readLE, readLE, ih fun i lt => h i (by omega), h w (by omega)]

/-- A read of a copied range. -/
theorem read_copy (h : Copy m heap dst src n) (ha : At x o a) (hb : At x o' dst)
    (fit : (o - o').toNat + w ≤ n) : readLE heap a w = readLE m (src + (o - o')) w := by
  refine read_bytes fun i lt => ?_
  rw [shift ha hb i, h _ (by omega), BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-- The bytes of a copy that was made one by one. -/
theorem copy_zero : Copy m heap dst src 0 := fun _ no => absurd no (Nat.not_lt_zero _)

/-- The distance `u'` is `i` more than `u`. -/
def later (u u' : Word) (i : Nat) : Bool := Nat.beq ((u.toNat + i) % 2 ^ 64) u'.toNat

/-- One more byte. The source addresses are given relative to the same base. -/
theorem copy_next {b y u u' : Word} {i : Nat} (h : Copy m heap dst src i)
    (read : readLE heap (dst + BitVec.ofNat 64 i) 1 = readLE m b 1) (hs : At y u src)
    (hb : At y u' b) (step : u' = u + BitVec.ofNat 64 i) : Copy m heap dst src (i + 1) := by
  intro j lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
  · exact h j lt
  · rw [show src + BitVec.ofNat 64 j = b by
      rw [show b = y + u' from hb, show src = y + u from hs, step, BitVec.add_assoc]]
    rw [readByte, readByte] at read
    have low (x : BitVec 8) : (x.zeroExtend 64).setWidth 8 = x := by simp
    rw [← low (heap _), read, low]

/-- The same at literal distances. -/
theorem copy_next_at {b y u u' : Word} {i : Nat} (h : Copy m heap dst src i)
    (read : readLE heap (dst + BitVec.ofNat 64 i) 1 = readLE m b 1) (hs : At y u src)
    (hb : At y u' b) (step : later u u' i = true) : Copy m heap dst src (i + 1) := by
  refine copy_next h read hs hb (BitVec.eq_of_toNat_eq ?_)
  rw [← Nat.eq_of_beq_eq_true step, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A word whose bytes were copied. -/
theorem read_copied (h : Copy m heap dst src n) : readLE heap dst n = readLE m src n :=
  read_bytes h

/-- A byte that was stored after loading it. -/
theorem clip_byte (m : Memory) (a : Word) :
    ((readLE m a 1 >>> 0).setWidth 8).setWidth 64 = readLE m a 1 := by
  rw [readByte, BitVec.ushiftRight_zero]
  simp

/-- A loaded word of 32 bits has no higher bits. -/
theorem clip_four (m : Memory) (a : Word) :
    ((readLE m a 4).setWidth 32).setWidth 64 = readLE m a 4 := by
  apply BitVec.eq_of_toNat_eq
  have := number_lt m a 4
  rw [← readLE_toNat m a (by decide)] at this
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

/-- A loaded word of 32 bits is below 2^32. -/
theorem four_lt (m : Memory) (a : Word) : (readLE m a 4).toNat < 2 ^ 32 := by
  rw [readLE_toNat _ _ (by decide)]
  exact number_lt m a 4

/-- A loaded word is zero if its extension by the sign is. -/
theorem signed_four_zero (m : Memory) (a : Word) :
    ((readLE m a 4).setWidth 32).signExtend 64 = 0#64 ↔ (readLE m a 4).toNat = 0 := by
  have small := four_lt m a
  have low : ((readLE m a 4).setWidth 32).toNat = (readLE m a 4).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt small]
  constructor
  · intro h
    have := toNat_signed ((readLE m a 4).setWidth 32)
    rw [h, low, BitVec.toNat_ofNat] at this
    split_ifs at this <;> omega
  · intro h
    rw [BitVec.eq_of_toNat_eq (y := 0#32) (low.trans h)]
    rfl

/-- The literal checks for a read of a copied range at the distance `d`. -/
def copied (o o' : Word) (w n d : Nat) : Bool :=
  inside o o' w n && Nat.beq (o - o').toNat d

/-- The same at a literal distance. -/
theorem read_copy_at (h : Copy m heap dst src n) (ha : At x o a) (hb : At x o' dst)
    (fit : copied o o' w n d = true) :
    readLE heap a w = readLE m (src + BitVec.ofNat 64 d) w := by
  simp only [copied, Bool.and_eq_true] at fit
  rw [read_copy h ha hb (Nat.le_of_ble_eq_true fit.1), ← Nat.eq_of_beq_eq_true fit.2,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A read of a cleared range. -/
theorem read_zeros (h : Zeros heap dst n) (ha : At x o a) (hb : At x o' dst)
    (fit : (o - o').toNat + w ≤ n) : readLE heap a w = 0#64 := by
  have all : ∀ i < w, heap (a + BitVec.ofNat 64 i) = 0 := fun i lt => by
    rw [shift ha hb i, h _ (by omega)]
  clear fit
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [readLE, ih fun i lt => all i (by omega), all w (by omega)]
    simp

/-- The same at a literal distance. -/
theorem read_zeros_at (h : Zeros heap dst n) (ha : At x o a) (hb : At x o' dst)
    (fit : inside o o' w n = true) : readLE heap a w = 0#64 :=
  read_zeros h ha hb (Nat.le_of_ble_eq_true fit)

/-- A copied number keeps its value. -/
theorem Copy.number (h : Copy m heap dst src n) : number heap dst n = number m src n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Symbolic.number, Symbolic.number, ih fun i lt => h i (by omega), h n (by omega)]

/-- A cleared number is zero. -/
theorem Zeros.number (h : Zeros heap dst n) : number heap dst n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Symbolic.number, ih fun i lt => h i (by omega), h n (by omega)]
    simp

end BtcLean.Impl.ISA.Symbolic
