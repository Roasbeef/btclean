import BtcLean.Impl.ISA.X86.ScriptHashStage

/-!
  # One element of the script stack on x86-64

  Checked claims:
  * The header and the bytes of every element can be read, and they have the
    values of the reference stack.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out out' : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' i : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)}

/-- What a step needs to know about an element of the stack. -/
theorem VerifyStage.element
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) (lt : i < rows.length) :
    UserSpan p.readable (out + word (24 * i)) 24 ∧
      readLE m (out + word (24 * i)) 8 = rows[i].ptr ∧
      readLE m (out + word (24 * i) + 8#64) 8 = rows[i].ptr + word rows[i].bytes.length ∧
      rows[i].bytes.length ≤ 520 ∧ UserSpan p.readable rows[i].ptr rows[i].bytes.length ∧
      ShaReply.argument m rows[i].ptr (word rows[i].bytes.length) = rows[i].bytes := by
  have row := h.stack.rows i lt
  have fits := h.stack.fits
  have small := h.stack.small
  have listed (b : Word × Nat) (mem : b ∈ stackBlocks out cap rows) :
      b ∈ S :: (verifyBlocks out cap rows out' cap' rows' temp ++ mine) :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ mem))
  refine ⟨?_, row.first, row.last, h.short _ (List.getElem_mem lt), ?_, row.data⟩
  · obtain ⟨b, mem, part⟩ := h.stack.header (lt_of_lt_of_le lt fits)
    exact fixed.ses.readable h.work ⟨b, listed b (List.mem_append_left _ mem), part⟩ (by simp)
  · by_cases none : rows[i].bytes = []
    · rw [none]
      exact ⟨by have := rows[i].ptr.isLt; dsimp only [List.length_nil]; omega,
        fun j lt => absurd lt (Nat.not_lt_zero _)⟩
    · obtain ⟨b, mem, part⟩ := row.inside none
      exact fixed.ses.readable h.work ⟨b, listed b (row_block (List.getElem_mem lt) mem), part⟩
        (lt_of_le_of_lt (h.short _ (List.getElem_mem lt)) (by decide))

end BtcLean.Impl.ISA.X86.ScriptHash
