import BtcLean.Impl.ISA.RV64.Chain.Go.Limbs
import BtcLean.Impl.ISA.Symbolic.Solve

/-!
  # A big integer of Go in memory

  A `big.Int` has a sign and a slice of 64-bit words. The slice starts with
  the lowest word and has no leading zeros. The sign of zero is positive.

  Checked claims:
  * An integer keeps its value if its two ranges are unchanged.
  * A new sign byte negates the integer.
  * The length and the sign byte determine whether it is negative, zero or
    positive.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The `big.Int` at `a` has the value `z`. Its slice starts at `d` and has
`len` of `cap` words. -/
structure Big (m : Memory) (a d : Word) (len cap : Nat) (z : Int) : Prop where
  /-- The sign. -/
  sign : readLE m a 1 = if z < 0 then 1#64 else 0#64
  /-- The start of the slice. -/
  ptr : readLE m (a + 8#64) 8 = d
  /-- The length of the slice. -/
  size : readLE m (a + 16#64) 8 = BitVec.ofNat 64 len
  /-- The capacity of the slice. -/
  room : readLE m (a + 24#64) 8 = BitVec.ofNat 64 cap
  /-- The words. -/
  limbs : Limbs m d len cap z.natAbs

variable {m heap : Memory} {a d : Word} {len cap : Nat} {z : Int}

/-- Unchanged ranges keep the integer. -/
theorem Big.same (h : Big m a d len cap z) (one : Same (a, 32) m heap)
    (two : Same (d, 8 * cap) m heap) : Big heap a d len cap z where
  sign := (one.read (by region)).trans h.sign
  ptr := (one.read (by region)).trans h.ptr
  size := (one.read (by region)).trans h.size
  room := (one.read (by region)).trans h.room
  limbs := h.limbs.same two

/-- A new sign byte negates the integer. -/
theorem Big.neg (h : Big m a d len cap z)
    (sign : readLE heap a 1 = if -z < 0 then 1#64 else 0#64)
    (one : Same (a + 8#64, 24) m heap) (two : Same (d, 8 * cap) m heap) :
    Big heap a d len cap (-z) where
  sign := sign
  ptr := (one.read (by region)).trans h.ptr
  size := (one.read (by region)).trans h.size
  room := (one.read (by region)).trans h.room
  limbs := by rw [Int.natAbs_neg]; exact h.limbs.same two

/-- Zero has no words. -/
theorem Big.zero_iff (h : Big m a d len cap z) : len = 0 ↔ z = 0 := by
  rw [h.limbs.zero_iff, Int.natAbs_eq_zero]

/-- The function has returned a new integer at `a` with the value `z`. Its
slice is new, too, and it has at most 64 words. -/
def NewBig (G : Program) (m heap : Memory) (a : Word) (z : Int) : Prop :=
  ∃ d len cap, Fresh G m heap [] (a, 32) ∧ Fresh G m heap [] (d, 8 * cap) ∧
    Owned G.p.readable G.p.writable 8 (a, 32) ∧
    Owned G.p.readable G.p.writable 8 (d, 8 * cap) ∧ Apart (a, 32) (d, 8 * cap) ∧
    Big heap a d len cap z ∧ cap ≤ 64

end BtcLean.Impl.ISA.RV64.Go
