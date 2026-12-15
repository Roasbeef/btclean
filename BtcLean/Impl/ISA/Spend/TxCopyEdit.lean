import BtcLean.Impl.ISA.Spend.TxCopyScripts

/-!
  # Local stores advance the two legacy input passes

  The two tables are separate. Each change is limited to one slice
  header or one 32-bit sequence at a particular index.

  Checked claims:
  * A new header leaves all earlier headers, outpoints and sequences intact.
  * Zeroing the next unsigned sequence preserves every script.
  * Skipping the selected sequence keeps its original value.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)

variable {m dest : Memory} {body : TxBody} {i j n k len w d : Nat} {ptr : Word}

private theorem row_add (h : n < 2 ^ 15) (off : Word) (le : off.toNat ≤ 96) :
    (row n + off).toNat = 0x4300000 + 96 * n + off.toNat := by
  rw [row, BitVec.toNat_add, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  change ((0x4300000 + 96 * n % _) % _ + _) % _ = _
  rw [Nat.mod_eq_of_lt (by omega : 96 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x4300000 + 96 * n < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem fields (hn : n < 2 ^ 15) (hj : j < 2 ^ 15) {a b : Word}
    (left : a.toNat + w ≤ 96) (right : b.toNat + d ≤ 96)
    (gap : n ≠ j ∨ a.toNat + w ≤ b.toNat ∨ b.toNat + d ≤ a.toNat) :
    DisjointRead (row n + a) w (row j + b) d := by
  have x := row_add hn a (by omega)
  have y := row_add hj b (by omega)
  apply separate <;> omega

private theorem InputPass.previous (pass : InputPass m body i ptr len n k)
    {z : Nat} {off : Word} (valid : z < body.inputs.val.length)
    (lo : 36 ≤ off.toNat) (hi : off.toNat + w ≤ 96)
    (frame : Framed m dest (row z + off) w) :
    (∀ j, j < body.inputs.val.length → readLE dest (inputTable + word (8 * j)) 8 = row j) ∧
    (∀ j (hj : j < body.inputs.val.length) b (hb : b < body.inputs.val[j].prevout.txid.val.length),
      dest (row j + word b) = body.inputs.val[j].prevout.txid.val[b].toBitVec) ∧
    (∀ j (hj : j < body.inputs.val.length),
      (readLE dest (row j + 32) 4).truncate 32 = body.inputs.val[j].prevout.vout.toBitVec) := by
  have bound := valid.trans_le pass.count
  have tables : DisjointRead (row z + off) w inputTable (8 * body.inputs.val.length) := by
    apply separate
    · rw [row_add bound off (by omega)]
      omega
    · change 0x4100000 + _ ≤ _
      have := pass.count
      omega
    right
    rw [row_add bound off (by omega)]
    change 0x4100000 + _ ≤ _
    have := pass.count
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact (frame _ _ (tables.field (8 * j) 8
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 hj))).trans (pass.slot j hj)
  · intro j hj b hb
    have gap := fields bound (hj.trans_le pass.count) (b := 0) (d := 32) hi (by decide)
      (.inr (.inr ((by decide : (0 : Word).toNat + 32 ≤ 36).trans lo)))
    rw [add_zero] at gap
    exact (frame.byte gap (hb.trans_le body.inputs.val[j].prevout.txid.property.le)).trans
      (pass.id j hj b hb)
  intro j hj
  have gap := fields bound (hj.trans_le pass.count) (b := 32) (d := 4) hi (by decide)
    (.inr (.inr lo))
  exact (congrArg (BitVec.truncate 32) (frame _ _ gap)).trans (pass.vout j hj)

/-- A store confined to the next script header advances only the
script pass, leaving the entire outpoint and sequence vectors intact. -/
theorem InputPass.setScript (pass : InputPass m body i ptr len n k)
    (valid : n < body.inputs.val.length) (frame : Framed m dest (row n + 40) 24)
    (header : SigningHeader dest n i ptr len) :
    InputPass dest body i ptr len (n + 1) k := by
  obtain ⟨slots, ids, nums⟩ := pass.previous valid (by decide) (by decide) frame
  refine ⟨pass.count, slots, ids, nums, ?_, ?_⟩
  · intro j hj h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | before
    · exact header
    exact (pass.script j hj before).after frame
      (fields (valid.trans_le pass.count) (hj.trans_le pass.count)
        (by decide) (by decide) (.inl before.ne'))
  intro j hj
  have gap := fields (valid.trans_le pass.count) (hj.trans_le pass.count)
    (a := 40) (b := 88) (w := 24) (d := 4) (by decide) (by decide) (.inr (by decide))
  exact (congrArg (BitVec.truncate 32) (frame _ _ gap)).trans (pass.sequence j hj)

/-- Clearing one unsigned sequence advances the second pass and keeps
all script headers, outpoints and other sequence values. -/
theorem InputPass.zeroSequence (pass : InputPass m body i ptr len n k)
    (valid : k < body.inputs.val.length) (other : k ≠ i)
    (frame : Framed m dest (row k + 88) 4)
    (zero : (readLE dest (row k + 88) 4).truncate 32 = 0) :
    InputPass dest body i ptr len n (k + 1) := by
  obtain ⟨slots, ids, nums⟩ := pass.previous valid (by decide) (by decide) frame
  refine ⟨pass.count, slots, ids, nums, ?_, ?_⟩
  · intro j hj h
    exact (pass.script j hj h).after frame
      (fields (valid.trans_le pass.count) (hj.trans_le pass.count)
        (by decide) (by decide) (.inr (by decide)))
  intro j hj
  by_cases same : j = k
  · subst j
    rw [ite_eq_left ⟨Nat.lt_succ_self k, other⟩]
    exact zero
  have gap := fields (valid.trans_le pass.count) (hj.trans_le pass.count)
    (a := 88) (b := 88) (w := 4) (d := 4) (by decide) (by decide) (.inl (Ne.symm same))
  simp only [frame _ _ gap, pass.sequence j hj, show j < k + 1 ↔ j < k by omega]

/-- At the selected slot advancing the sequence cursor requires no write. -/
theorem InputPass.skipSelected (pass : InputPass m body i ptr len n i) :
    InputPass m body i ptr len n (i + 1) := by
  refine { pass with sequence := ?_ }
  intro j hj
  simp only [pass.sequence j hj, show (j < i + 1 ∧ j ≠ i) ↔ (j < i ∧ j ≠ i) by omega]

end BtcLean.Impl.ISA.Spend.TxCopy
