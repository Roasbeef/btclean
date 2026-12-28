import BtcLean.Impl.ISA.RV64.CoreSecpLibrary
import BtcLean.Impl.ISA.RV64.Tape.FunctionServes
import BtcLean.Impl.ISA.Secp.Encoding

/-!
  # From a legal call of the library to a run of the linked code

  The theorems of the parsers speak about a symbolic run. This module has the parts that turn
  them into statements about the calls of the spend theorems.

  Checked claims:
  * The arguments of a legal call give the memory ranges of a function with one stack area.
  * Memory outside the stack of the library contract does not change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSecp

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.CoreSpend (secpStack ClearOfCall)
open BtcLean.Impl.ISA.Secp (quad)

variable {s : State} {x : Word} {n depth : Nat}

/-- The top part of a permitted stack is permitted. -/
theorem top_span {permit : Word → Prop} {sp : Word}
    (h : Span permit (sp - BitVec.ofNat 64 secpStack) secpStack) (le : depth ≤ secpStack)
    (ne : 0 < depth) : Span permit (sp - BitVec.ofNat 64 depth) depth := by
  have same : sp - BitVec.ofNat 64 depth =
      sp - BitVec.ofNat 64 secpStack + BitVec.ofNat 64 (secpStack - depth) := by
    unfold secpStack at le ⊢
    bv_omega
  have size : secpStack - depth < 2 ^ 64 := by
    have : secpStack < 2 ^ 64 := by decide
    omega
  have fit := h.1
  have room : (sp - BitVec.ofNat 64 depth).toNat =
      (sp - BitVec.ofNat 64 secpStack).toNat + (secpStack - depth) := by
    have : secpStack - depth < secpStack := by
      have : 0 < secpStack := by decide
      omega
    rw [same, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, fun i lt => ?_⟩
  rw [same, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.2 _ (by omega)

/-- An address outside the stack of the library is outside each top part of it. -/
theorem outside_top {sp y : Word} (le : depth ≤ secpStack)
    (h : secpStack ≤ (y - (sp - BitVec.ofNat 64 secpStack)).toNat) :
    depth ≤ (y - (sp - BitVec.ofNat 64 depth)).toNat := by
  have size : secpStack < 2 ^ 64 := by decide
  have d : (BitVec.ofNat 64 depth).toNat = depth := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have t : (BitVec.ofNat 64 secpStack).toNat = secpStack := rfl
  bv_omega

/-- The stack area of a function and an object outside the call are apart. -/
theorem stack_apart (clear : ClearOfCall s x n) (le : depth ≤ secpStack) :
    DisjointRead (s.regs 2 - BitVec.ofNat 64 depth) depth x n :=
  fun j lt => outside_top le (clear j lt)

/-- An object outside the call is apart from the stack area. -/
theorem object_apart (clear : ClearOfCall s x n) (le : depth ≤ secpStack) :
    DisjointRead x n (s.regs 2 - BitVec.ofNat 64 depth) depth := by
  intro j lt
  by_contra near
  have inside := Nat.lt_of_not_le near
  have out := clear _ inside
  have back : x + BitVec.ofNat 64 ((s.regs 2 - BitVec.ofNat 64 depth + BitVec.ofNat 64 j -
      x).toNat) = s.regs 2 - BitVec.ofNat 64 depth + BitVec.ofNat 64 j := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  rw [back] at out
  have size : secpStack < 2 ^ 64 := by decide
  have d : (BitVec.ofNat 64 depth).toNat = depth := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have t : (BitVec.ofNat 64 secpStack).toNat = secpStack := rfl
  have i : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  bv_omega

/-- The eight words of an object with 64 bytes. -/
theorem eight_words (m : Memory) (p : Word) :
    (List.range 8).map (fun k => readLE m (p + BitVec.ofNat 64 (8 * k)) 8) =
      quad m p ++ quad m (p + 32) := by
  have step (i : Word) : p + 32 + i = p + (32 + i) := BitVec.add_assoc ..
  change [readLE m (p + 0) 8, readLE m (p + 8) 8, readLE m (p + 16) 8, readLE m (p + 24) 8,
      readLE m (p + 32) 8, readLE m (p + 40) 8, readLE m (p + 48) 8, readLE m (p + 56) 8] =
    [readLE m p 8, readLE m (p + 8) 8, readLE m (p + 16) 8, readLE m (p + 24) 8,
      readLE m (p + 32) 8, readLE m (p + 32 + 8) 8, readLE m (p + 32 + 16) 8,
      readLE m (p + 32 + 24) 8]
  rw [step, step, step, show p + 0 = p from BitVec.add_zero p]
  rfl

end BtcLean.Impl.ISA.RV64.CoreSecp
