import BtcLean.Impl.ISA.RV64.KeyPathCalled

/-!
  # The witness of the signed input in the engine on RV64

  Step finds the witness of the signed input in the copy of the transaction
  that the engine holds.

  Checked claims:
  * The transaction stays in place while the engine keeps its fields.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {I : Word → Prop} {vm wit : Word} {i n : Nat} {m : Memory}

/-- The engine holds the transaction, and the witness of its input `i` has `n`
items with their headers at `wit`. -/
structure Looked (p : Permissions) (I : Word → Prop) (vm wit : Word) (i n : Nat) (m : Memory) :
    Prop where
  /-- The transaction can be read. -/
  tx : TxRead.Spans (fun x => p.readable x ∧ Head I vm x) m (vm + 8)
  /-- Its parts are aligned. -/
  lined : TxRead.Aligned m (vm + 8)
  /-- The index names an input. -/
  index : readLE m (vm + 72) 8 = word i ∧ i < TxRead.count m (vm + 8 + 8)
  /-- The number of items. -/
  count : readLE m (TxRead.entry m (vm + 8 + 8) i + 72) 8 = word n
  /-- The headers of the items. -/
  table : readLE m (TxRead.entry m (vm + 8 + 8) i + 64) 8 = wit

/-- The transaction stays in place while the engine keeps its fields. -/
theorem Looked.move {heap : Memory} (h : Looked p I vm wit i n m)
    (head : ∀ x, Head I vm x → heap x = m x)
    (chosen : readLE heap (vm + 72) 8 = readLE m (vm + 72) 8) :
    Looked p I vm wit i n heap := by
  have both : ∀ x, p.readable x ∧ Head I vm x → heap x = m x := fun x h => head x h.2
  have row : TxRead.entry heap (vm + 8 + 8) i = TxRead.entry m (vm + 8 + 8) i :=
    entry_kept both h.tx h.index.2
  have record := h.tx.input _ h.index.2
  have number : TxRead.count heap (vm + 8 + 8) = TxRead.count m (vm + 8 + 8) := by
    unfold TxRead.count
    rw [BitVec.add_assoc (vm + 8)]
    exact congrArg BitVec.toNat (TxRead.Spans.keep both (h.tx.header.field 16 8 (by decide)))
  refine ⟨h.tx.kept both, Taproot.lined_kept h.lined h.tx both, ⟨chosen.trans h.index.1, ?_⟩,
    ?_, ?_⟩
  · rw [number]
    exact h.index.2
  · rw [row]
    exact (TxRead.Spans.keep both (record.field 72 8 (by decide))).trans h.count
  rw [row]
  exact (TxRead.Spans.keep both (record.field 64 8 (by decide))).trans h.table

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
