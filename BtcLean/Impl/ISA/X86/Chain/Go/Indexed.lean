import BtcLean.Impl.ISA.RV64.Chain.Go.Rows
import BtcLean.Impl.ISA.X86.Chain.Go.Program

/-!
  # Loops over an array with an index

  The RV64 code of a loop moves a pointer to the next element. The x86-64 code
  adds a multiple of the index to the address of the array. These lemmas start
  such a loop and move it to the next element.

  Checked claims:
  * `rows_first`, `rows_next`: the rest of an array lies behind the elements in
    front of the index.
  * `rows_cons`: the first element of an array can be read.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (Given Rows)
open BtcLean.Impl.ISA.Symbolic Wide

variable {α : Type} {G : RV64.Go.Program} {S : Given} {stride : Nat} {P : Word → α → Prop}
  {a : Word} {xs : List α} {i : Nat}

/-- The array starts at the index zero. -/
theorem rows_first (h : Rows G S 8 P a xs) : Rows G S 8 P (a + BitVec.ofNat 64 0 <<< 3) xs := by
  simpa using h

/-- The array behind the element `i` starts at the element `i + 1`. -/
theorem rows_next (h : Rows G S 8 P (a + BitVec.ofNat 64 i <<< 3 + 8#64) xs) :
    Rows G S 8 P (a + BitVec.ofNat 64 (i + 1) <<< 3) xs := by
  have : a + BitVec.ofNat 64 i <<< 3 + 8#64 = a + BitVec.ofNat 64 (i + 1) <<< 3 := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rwa [this] at h

/-- The first element of an array. -/
theorem rows_cons {G : Program} {x : α} (h : Rows G.base S stride P a (x :: xs)) :
    Shown (reads G.p) 8 (a, stride) ∧ Within S.I (a, stride) ∧ P a x ∧
      Rows G.base S stride P (a + BitVec.ofNat 64 stride) xs := h

end BtcLean.Impl.ISA.X86.Go
