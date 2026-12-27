import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # Copied and cleared ranges

  The C library copies and fills byte ranges. Afterwards the program reads
  them in words of another size.

  Checked claims:
  * A read of a copied range gives the bytes of its source.
  * A read of a cleared range gives zero.
  * A copied number keeps its value.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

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
