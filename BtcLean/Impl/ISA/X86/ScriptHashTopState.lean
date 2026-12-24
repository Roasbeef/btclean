import BtcLean.Impl.ISA.X86.ScriptHashElement
import BtcLean.Impl.ISA.X86.ScriptHashResult

/-!
  # The top element for the Boolean tests on x86-64

  Checked claims:
  * The top of the script stack is the top of the reference stack.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (castToBool)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out out' : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)}

/-- What the Boolean test needs to know about the top element. -/
theorem VerifyStage.top
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) :
    ∃ (a : Word) (bytes : List UInt8),
      (topTrue (stackItems rows) = true ↔ 0 < rows.length ∧ castToBool bytes = true) ∧
      (0 < rows.length → UserSpan p.readable (out + word (24 * (rows.length - 1))) 24 ∧
        readLE m (out + word (24 * (rows.length - 1))) 8 = a ∧
        readLE m (out + word (24 * (rows.length - 1)) + 8#64) 8 = a + word bytes.length ∧
        bytes.length ≤ 520 ∧ UserSpan p.readable a bytes.length ∧
        ShaReply.argument m a (word bytes.length) = bytes) := by
  rcases List.eq_nil_or_concat rows with rfl | ⟨init, row, rfl⟩
  · exact ⟨0, [], by simp [stackItems, topTrue], fun lt => absurd lt (Nat.lt_irrefl _)⟩
  · rw [List.concat_eq_append] at h ⊢
    have facts := h.element fixed (i := init.length) (by simp)
    simp only [List.getElem_concat_length] at facts
    refine ⟨row.ptr, row.bytes, by simp [stackItems_snoc, topTrue], fun _ => ?_⟩
    simpa using facts

end BtcLean.Impl.ISA.X86.ScriptHash
