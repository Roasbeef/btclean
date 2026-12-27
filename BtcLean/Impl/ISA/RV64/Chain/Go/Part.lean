import BtcLean.Impl.ISA.RV64.WideLoaded
import Lean.Elab.Term

/-!
  # A part of a long function

  The kernel walks through all bytes of a function each time it decodes an
  instruction. For a long function this takes too much memory. A proof can use
  the parts of the function instead. Each one is an image of its own.

  Checked claims:
  * `loaded_part`: the parts of a loaded image are loaded.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open Lean Elab Term Meta
open BtcLean.Impl.Btcd.RiscV (Memory)
open Wide

/-- The bytes from `a` up to `b` of an array, as a literal. -/
elab "bytes! " code:ident a:num b:num : term => do
  let code ← elabTerm code none
  let type ← inferType code
  let all ← unsafe evalExpr (Array (BitVec 8)) type code
  return toExpr (all.extract a.getNat b.getNat)

/-- A part of a loaded image is loaded. -/
theorem loaded_part {p : Permissions} {i j : CodeImage} {m : Memory} (h : Loaded p i m) (off : Nat)
    (even : off % 2 = 0) (base : j.base = i.base + BitVec.ofNat 64 off)
    (same : (i.bytes.toList.drop off).take j.bytes.size = j.bytes.toList)
    (fit : off + j.bytes.size ≤ i.bytes.size) : Loaded p j m := by
  obtain ⟨bytes, start, room, may⟩ := h
  have at_ (k : Nat) :
      j.base + BitVec.ofNat 64 k = i.base + BitVec.ofNat 64 (off + k) := by
    rw [base, BitVec.add_assoc, ← BitVec.ofNat_add]
  have number : j.bytes.size ≠ 0 → j.base.toNat = i.base.toNat + off := fun some => by
    rw [base, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨fun k lt => ?_, ?_, ?_, fun k lt => ?_⟩
  · rw [at_, bytes _ (by omega), getElem!_pos i.bytes _ (by omega), getElem!_pos j.bytes _ lt]
    have : j.bytes.toList[k]'(by simpa using lt) = i.bytes.toList[off + k]'(by simp; omega) := by
      simp only [← same, List.getElem_take, List.getElem_drop]
    simpa using this.symm
  · rw [base, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · by_cases none : j.bytes.size = 0
    · have := j.base.isLt
      omega
    · rw [number none]
      omega
  · rw [at_]
    exact may _ (by omega)

end BtcLean.Impl.ISA.RV64.Go
