import BtcLean.Impl.ISA.RV64.Chain.BtcdTxCoinbase

/-!
  # The last clause of btcd's transaction check on RV64

  CheckTransactionSanity bounds the script of a coinbase transaction. In all
  other transactions it looks for an input that spends the null output.

  Checked claims:
  * `leads_txLast`: the function finds an error exactly when the last clause of
    the rule fails.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function goes on at `0x2f4124` or at `0x2f4204` when the clause fails and
otherwise at `0x2f41ae`. -/
theorem leads_txLast {post : Btcd.RiscV.State → Prop} {A : Activation}
    {sp a self back : Word} {e : Nat} (lib : BlockLibrary G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 584))
    (slot : Owned G.p.readable G.p.writable 8 (sp + 592#64, 8))
    (outer : Shown G.p.readable 8 (self, 8)) (outer' : Within S.I (self, 8))
    (msg : readLE S.start self 8 = a) {tx : Tx} (at_ : TxAt G S a tx) (some : slots tx ≠ [])
    (st : TxState G S A sp a self back e r m) (at5 : r 5 = a)
    (bad : ¬(if tx.Coinbase then tx.FirstScriptSigSizeWithinCoinbaseBounds
        else tx.AllInputOutpointsNeNull) → ∀ q heap at_, at_ = 0x2f4124#64 ∨ at_ = 0x2f4204#64 →
      TxState G S A sp a self back e q heap → Leads G.p G.lib ⟨at_, q, heap⟩ post)
    (good : (if tx.Coinbase then tx.FirstScriptSigSizeWithinCoinbaseBounds
        else tx.AllInputOutpointsNeNull) → ∀ q heap,
      TxState G S A sp a self back e q heap → Leads G.p G.lib ⟨0x2f41ae#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f4090#64, r, m⟩ post := by
  have shown := at_.shown
  have within := at_.own
  have len := at_.ins.len
  have lt := at_.ins.small
  simp only [BitVec.add_assoc, addLiterals] at len
  refine leads_txCoinbase lib gl frame slot outer outer' msg at_ some st at5
    (fun yes q heap at5 st => ?_) fun no q heap at5 st => ?_
  · rw [ite_eq_left yes] at bad good
    obtain ⟨x, one, null⟩ := (btcdCoinbase_iff tx).mp yes
    have rows := at_.inputs
    have ins : tx.body.inputs.val = [x.input] := by rw [← slots_inputs, one]; rfl
    rw [one] at rows len
    rw [List.length_singleton] at len
    obtain ⟨shown', inside, input, -⟩ := rows
    have shownx := input.shown
    have ownx := input.own
    have size := input.script.1.len
    have small := input.script.1.small
    simp only [BitVec.add_assoc, addLiterals] at size
    simp only [Tx.FirstScriptSigSizeWithinCoinbaseBounds, ins,
      Consensus.minCoinbaseScriptSigSize, Consensus.maxCoinbaseScriptSigSize] at bad good
    obtain ⟨now, jumps, code, top, thread, link, own, arg⟩ := st
    have still := now.world.still
    have skirts := now.skirts
    go_run 1390 1252
    have both : (BitVec.ofNat 64 x.input.scriptSig.code.val.length +
        18446744073709551614#64).toNat ≤ 98 ↔ 2 ≤ x.input.scriptSig.code.val.length ∧
        x.input.scriptSig.code.val.length ≤ 100 := by
      rw [BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
    refine leads_branch (fun fits => ?_) fun wrong => ?_
    · exact good (both.mp fits) _ _ (by tx_state)
    · exact bad (both.not.mp wrong) _ _ _ (.inl rfl) (by tx_state)
  · rw [ite_eq_right no] at bad good
    obtain ⟨now, jumps, code, top, thread, link, own, arg⟩ := st
    have still := now.world.still
    have skirts := now.skirts
    have eq : (∀ x ∈ slots tx, x.input.prevout ≠ OutPoint.null) ↔ tx.AllInputOutpointsNeNull := by
      simp [Tx.AllInputOutpointsNeNull, TxBody.spends, ← slots_inputs]
    rw [← eq] at bad good
    go_run 1412
    exact leads_txNulls lib gl frame lt (slots tx) (by tx_state) (i := 0) (by omega) (by tx_fact)
      (by tx_fact) (by simpa only [↓readPut, readKnown] using at_.inputs) (by tx_fact)
      (fun h q heap => bad h q heap _ (.inr rfl)) good

end BtcLean.Impl.ISA.RV64.Chain
