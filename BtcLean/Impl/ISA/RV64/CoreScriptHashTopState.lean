import BtcLean.Impl.ISA.RV64.CoreScriptHashElement
import BtcLean.Impl.ISA.RV64.CoreScriptHashTopCode
import BtcLean.Impl.ISA.X86.ScriptHashResult

/-!
  # The top element for the Boolean tests on RV64

  Checked claims:
  * The top of the script stack is the top of the reference stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (topTrue)
open BtcLean.Script (castToBool)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)}

/-- What the Boolean test needs to know about the top element. -/
theorem VerifyStage.top
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) :
    ∃ (a : Word) (bytes : List UInt8),
      (topTrue (stackItems rows) = true ↔ 0 < rows.length ∧ castToBool bytes = true) ∧
      TopFacts p m out a bytes rows.length := by
  have fits := h.stack.fits
  have small := h.stack.small
  rcases List.eq_nil_or_concat rows with rfl | ⟨init, row, rfl⟩
  · exact ⟨0, [], by simp [stackItems, topTrue], fun lt => absurd lt (Nat.lt_irrefl _)⟩
  · rw [List.concat_eq_append] at h fits ⊢
    obtain ⟨read, first, last, short, can, from_⟩ := h.element fixed (i := init.length) (by simp)
    simp only [List.getElem_concat_length] at first last short can from_
    have even := h.even
    refine ⟨row.ptr, row.bytes, by simp [stackItems_snoc, topTrue], fun _ => ?_⟩
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at fits ⊢
    refine ⟨read, ?_, first, last, short, can, from_⟩
    rw [BitVec.toNat_add, X86.Counts.value (by omega)]
    omega

end BtcLean.Impl.ISA.RV64.CoreScriptHash
