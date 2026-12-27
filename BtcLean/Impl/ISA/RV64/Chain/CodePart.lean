import BtcLean.Impl.ISA.RV64.WideLoaded

/-!
  # A part of a long function

  The kernel decodes the code of a run from the bytes of its function. Each
  read walks from the first byte to the instruction, so a function with ten
  thousand bytes makes every step slow. A run can use a short part of the
  function instead. The part has its own literal bytes, and one comparison
  shows that the function contains them.

  Checked claims:
  * If a function is in executable memory, so is every part of it that starts
    at an even offset.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open Lean Meta Elab Term
open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- `code_bytes% code off n` is the literal array of the `n` bytes of `code`
from the offset `off` on. -/
syntax (name := codeBytes) "code_bytes% " ident num num : term

/-- Read the bytes of the function and write them as a literal. -/
@[term_elab codeBytes] unsafe def elabCodeBytes : TermElab := fun stx _ => do
  let type := mkApp (mkConst ``Array [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
  let code ← elabTermEnsuringType stx[1] type
  let bytes ← evalExpr (Array (BitVec 8)) type (← instantiateMVars code)
  let off := stx[2].toNat
  let n := stx[3].toNat
  unless off + n ≤ bytes.size do throwError "the function has only {bytes.size} bytes"
  return toExpr (bytes.extract off (off + n))

/-- A part of a function in executable memory is itself in executable memory. -/
theorem Loaded.part {p : Permissions} {i j : CodeImage} {m : Memory} (h : Loaded p i m) (off : Nat)
    (even : Nat.beq (off % 2) 0 = true) (at_ : j.base = i.base + BitVec.ofNat 64 off)
    (same : (i.bytes.toList.drop off).take j.bytes.size = j.bytes.toList)
    (inside : Nat.ble (off + j.bytes.size) i.bytes.size = true) : Loaded p j m := by
  have fits := Nat.le_of_ble_eq_true inside
  have even := Nat.eq_of_beq_eq_true even
  obtain ⟨mapped, start, room, span⟩ := h
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add, mapped (off + k) (by omega)]
    have one : (i.bytes.toList.drop off |>.take j.bytes.size)[k]? = j.bytes.toList[k]? := by
      rw [same]
    rw [List.getElem?_take, ite_eq_left hk, List.getElem?_drop] at one
    simp only [Array.getElem?_toList] at one
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, one]
  · rw [at_]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · refine ⟨?_, fun k hk => ?_⟩
    · rw [at_]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact span (off + k) (by omega)

end BtcLean.Impl.ISA.RV64.Wide
