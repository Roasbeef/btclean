import BtcLean.Impl.ISA.TaprootSpent

/-!
  # A slice with the outputs that a transaction spends

  btcd's fetchPrevOuts asks the fetcher for the output of each input, and it
  stores the pointers in a new slice. The transaction hashes read this slice.

  Checked claims:
  * The slice stays valid while its bytes and the bytes of its outputs stay the
    same.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The slice at `ptr` points to the outputs `outs`. A message with one of
their scripts has at most `most` bytes. -/
structure SpentTable (P : Word → Prop) (m : Memory) (ptr : Word) (outs : List TxOut)
    (most : Nat) : Prop where
  /-- The pointers lie in permitted memory. -/
  cells : Span P ptr (8 * outs.length)
  /-- Each pointer leads to its output. -/
  row : ∀ j (lt : j < outs.length),
    Taproot.SpentAt P m (readLE m (ptr + word (8 * j)) 8) outs[j] most
  /-- Each script has a sufficient capacity. -/
  full : ∀ j < outs.length, TxRead.count m (readLE m (ptr + word (8 * j)) 8 + 8) ≤
      (readLE m (readLE m (ptr + word (8 * j)) 8 + 24) 8).toNat ∧
    (readLE m (readLE m (ptr + word (8 * j)) 8 + 24) 8).toNat < 2 ^ 63

variable {P Q : Word → Prop} {m heap : Memory} {ptr : Word} {outs : List TxOut} {most j : Nat}

namespace SpentTable

/-- One pointer. -/
theorem cell (h : SpentTable P m ptr outs most) (lt : j < outs.length) :
    Span P (ptr + word (8 * j)) 8 := h.cells.field (8 * j) 8 (by omega)

/-- The slice stays valid while its bytes do. -/
theorem kept (h : SpentTable P m ptr outs most) (same : ∀ x, P x → Q x ∧ heap x = m x) :
    SpentTable Q heap ptr outs most := by
  have byte : ∀ x, P x → heap x = m x := fun x mem => (same x mem).2
  have head {j : Nat} (lt : j < outs.length) := TxRead.Spans.keep byte (h.cell lt)
  refine ⟨h.cells.mono fun x mem => (same x mem).1, fun j lt => ?_, fun j lt => ?_⟩
  · rw [head lt]
    exact (h.row j lt).kept same
  have part (off : Nat) (fits : off + 8 ≤ 32) :=
    TxRead.Spans.keep byte ((h.row j lt).record.field off 8 fits)
  have cap : readLE heap (readLE m (ptr + word (8 * j)) 8 + 24) 8 = _ := part 24 (by decide)
  have len : TxRead.count heap (readLE m (ptr + word (8 * j)) 8 + 8) =
      TxRead.count m (readLE m (ptr + word (8 * j)) 8 + 8) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (part 16 (by decide))
  rw [head lt, len, cap]
  exact h.full j lt

end SpentTable

end BtcLean.Impl.ISA
