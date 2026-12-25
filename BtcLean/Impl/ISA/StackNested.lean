import BtcLean.Impl.ISA.StackBlock

/-!
  # The stack block of a nested call

  The block of a call lies inside the block of its caller, which includes
  the stack used by calls. The caller's operands lie outside both.

  Checked claims:
  * A range outside a block is outside each block nested in it.
  * A byte outside a range is outside each part of the range.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead)

variable {ok : Word → Prop} {z y : Word × Nat} {sp d a : Word} {n : Nat}

/-- The block `y` around `sp + d` lies inside the block `z` around `sp`. -/
def StackBlock.Nested (z y : Word × Nat) (d : Word) : Prop := (d + y.1 - z.1).toNat + y.2 ≤ z.2

instance (z y : Word × Nat) (d : Word) : Decidable (StackBlock.Nested z y d) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- A range outside a block is outside each nested block. -/
theorem StackBlock.Away.nested (h : StackBlock.Away z sp a n) (fit : StackBlock.Nested z y d) :
    StackBlock.Away y (sp + d) a n := by
  have := DisjointRead.storeField h (d + y.1 - z.1).toNat y.2 fit
  rwa [StackBlock.rebase, ← BitVec.add_assoc] at this

/-- A caller range of a routine is a caller range of its calls. -/
theorem StackBlock.Foreign.nested (h : StackBlock.Foreign ok z sp a n)
    (fit : StackBlock.Nested z y d) : StackBlock.Foreign ok y (sp + d) a n :=
  ⟨h.1, h.2.nested fit⟩

/-- A byte outside a range is outside each part of it. -/
theorem StackBlock.outer {a y : Word} {k off : Nat} (h : n ≤ (y - a).toNat) (fit : off + k ≤ n) :
    k ≤ (y - (a + BitVec.ofNat 64 off)).toNat := by
  have away : DisjointRead a n y 1 := by
    intro j lt
    obtain rfl : j = 0 := by omega
    simpa using h
  simpa using away.storeField off k fit 0 (by decide)

end BtcLean.Impl.ISA
