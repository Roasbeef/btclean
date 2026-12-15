import BtcLean.Impl.ISA.Spend.TxCopyView
import BtcLean.Impl.ISA.Spend.TxBuffers
import BtcLean.Impl.ISA.Spend.LegacyOutputs

/-!
  # Editing the output records for SINGLE

  The output slice may shrink, but all original table slots and
  records still exist. Keeping the entire array in the invariant
  gives the same starting point for all signing modes.

  Checked claims:
  * The completed copy starts with no blanked rows.
  * A framed edit of the next record advances only the blank prefix.
  * Writes outside both arrays preserve every record and slot.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Script.Sighash
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)

/-- Each copied output occupies four words in the row allocation. -/
def outputRow (j : Nat) : Word := outputRows + word (32 * j)

/-- In a partially edited copy, each of the first `n` rows has value
minus one and a nil script. All remaining fields retain their source values. -/
structure OutputPass (m : Memory) (body : TxBody) (n : Nat) : Prop where
  /-- The original length fits the actual table and row allocations. -/
  count : body.outputs.val.length ≤ 2 ^ 17
  /-- The prefix does not extend past the copied rows. -/
  bound : n ≤ body.outputs.val.length
  /-- Each table slot points at its corresponding record. -/
  slot : ∀ j, j < body.outputs.val.length → readLE m (outputTable + word (8 * j)) 8 = outputRow j
  /-- The record retains its amount and script unless it was already blanked. -/
  record : ∀ j (hj : j < body.outputs.val.length), TxRecord.OutputAt m (outputRow j)
    (if j < n then 0 else TxFixture.outputScript body j)
    (if j < n then blankOutput else body.outputs.val[j])

variable {m dest : Memory} {body : TxBody} {n j size : Nat} {addr : Word}

/-- All copied output records begin with their original amount and
script before any SINGLE edits. -/
theorem OutputPass.start (count : body.outputs.val.length ≤ 2 ^ 17)
    (copy : ∀ j (hj : j < body.outputs.val.length),
      readLE m (outputTable + word (8 * j)) 8 = outputRows + word (32 * j) ∧
      TxRecord.OutputAt m (outputRows + word (32 * j))
        (TxFixture.outputScript body j) body.outputs.val[j]) : OutputPass m body 0 := by
  refine ⟨count, Nat.zero_le _, fun j hj => (copy j hj).1, ?_⟩
  intro j hj
  simpa only [Nat.not_lt_zero, ↓reduceIte, outputRow] using (copy j hj).2

private theorem keepOutput {p : Word} {txout : TxOut}
    (h : TxRecord.OutputAt m (outputRow j) p txout)
    (frame : Framed m dest addr size) (gap : DisjointRead addr size (outputRow j) 32) :
    TxRecord.OutputAt dest (outputRow j) p txout := by
  have amt := frame _ _ (gap.field 0 8 (by decide))
  rw [BitVec.add_zero] at amt
  simp only [TxRecord.OutputAt, TxRecord.ScriptAt, BitVec.add_assoc] at h ⊢
  exact ⟨amt.trans h.1, (frame _ _ (gap.field 8 8 (by decide))).trans h.2.1,
    (frame _ _ (gap.field 16 8 (by decide))).trans h.2.2.1,
    (frame _ _ (gap.field 24 8 (by decide))).trans h.2.2.2⟩

private theorem keepSlot (pass : OutputPass m body n)
    (frame : Framed m dest addr size)
    (slots : DisjointRead addr size outputTable (8 * body.outputs.val.length))
    (j : Nat) (hj : j < body.outputs.val.length) :
    readLE dest (outputTable + word (8 * j)) 8 = outputRow j :=
  (frame _ _ (slots.field (8 * j) 8
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 hj))).trans (pass.slot j hj)

/-- A disjoint write leaves the entire partially edited array intact. -/
theorem OutputPass.after (pass : OutputPass m body n) (frame : Framed m dest addr size)
    (slots : DisjointRead addr size outputTable (8 * body.outputs.val.length))
    (rows : DisjointRead addr size outputRows (32 * body.outputs.val.length)) :
    OutputPass dest body n := by
  refine ⟨pass.count, pass.bound, keepSlot pass frame slots, ?_⟩
  intro j hj
  exact keepOutput (pass.record j hj) frame
    (rows.field _ _ (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 32 hj))

/-- The actual output row address fits without word wraparound. -/
theorem outputRow_toNat (h : j < 2 ^ 17) :
    (outputRow j).toNat = 0x4600000 + 32 * j := by
  rw [outputRow, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  change (0x4600000 + 32 * j % _) % _ = _
  rw [Nat.mod_eq_of_lt (by omega : 32 * j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

/-- Replacing the next copied record by the blank value advances
the prefix and keeps all other records and pointer slots in order. -/
theorem OutputPass.next (pass : OutputPass m body n) (lt : n < body.outputs.val.length)
    (frame : Framed m dest (outputRow n) 32)
    (blank : TxRecord.OutputAt dest (outputRow n) 0 blankOutput) :
    OutputPass dest body (n + 1) := by
  have count := pass.count
  have bound := outputRow_toNat (lt.trans_le count)
  have table : outputTable.toNat = 0x4200000 := by decide
  have safe : DisjointRead (outputRow n) 32 outputTable (8 * body.outputs.val.length) := by
    apply separate <;> omega
  refine ⟨count, lt, keepSlot pass frame safe, ?_⟩
  intro j hj
  by_cases atRow : j = n
  · subst j
    simpa only [Nat.lt_succ_self, ↓reduceIte] using blank
  have other := outputRow_toNat (hj.trans_le count)
  simp only [show j < n + 1 ↔ j < n by omega]
  exact keepOutput (pass.record j hj) frame (by apply separate <;> omega)

end BtcLean.Impl.ISA.Spend.TxCopy
