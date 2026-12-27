import BtcLean.Impl.ISA.RV64.Chain.BtcdTxNulls

/-!
  # The test for a coinbase in btcd's transaction check on RV64

  Checked claims:
  * `btcdCoinbase_iff`: a coinbase transaction has one input, which spends the null
    output.
  * `leads_txCoinbase`: the inlined IsCoinBaseTx decides this.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

/-- The transaction is a coinbase when its only input spends the null output. -/
theorem btcdCoinbase_iff (tx : Tx) : tx.Coinbase ↔
    ∃ x, slots tx = [x] ∧ x.input.prevout = OutPoint.null := by
  unfold Tx.Coinbase
  rw [← slots_inputs]
  match slots tx with
  | [] => simp
  | [x] => simp
  | x :: y :: xs => simp

set_option maxRecDepth 65536 in
/-- The test for a coinbase transaction. The function goes on at `0x2f4104` for a
coinbase and otherwise at `0x2f40f4`. -/
theorem leads_txCoinbase {post : Btcd.RiscV.State → Prop} {A : Activation}
    {sp a self back : Word} {e : Nat} (lib : BlockLibrary G) (gl : Globals G S)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 584))
    (slot : Owned G.p.readable G.p.writable 8 (sp + 592#64, 8))
    (outer : Shown G.p.readable 8 (self, 8)) (outer' : Within S.I (self, 8))
    (msg : readLE S.start self 8 = a) {tx : Tx} (at_ : TxAt G S a tx) (some : slots tx ≠ [])
    (st : TxState G S A sp a self back e r m) (at5 : r 5 = a)
    (yes : tx.Coinbase → ∀ q heap, q 5 = a → TxState G S A sp a self back e q heap →
      Leads G.p G.lib ⟨0x2f4104#64, q, heap⟩ post)
    (no : ¬tx.Coinbase → ∀ q heap, q 5 = a → TxState G S A sp a self back e q heap →
      Leads G.p G.lib ⟨0x2f40f4#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f4090#64, r, m⟩ post := by
  obtain ⟨now, jumps, code, top, thread, link, own, arg⟩ := st
  have shown := at_.shown
  have within := at_.own
  have still := now.world.still
  have skirts := now.skirts
  have len := at_.ins.len
  have lt := at_.ins.small
  have rows := at_.inputs
  simp only [BitVec.add_assoc, addLiterals] at len
  rw [btcdCoinbase_iff] at yes no
  generalize slots tx = xs at *
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  obtain ⟨shown', inside, one, rest⟩ := rows
  have vout := one.index
  have bytes : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
  have shownx := one.shown
  have ownx := one.own
  go_run
  have single : BitVec.ofNat 64 (x :: xs).length + 18446744073709551615#64 = 0#64 ↔ xs = [] := by
    rw [List.length_cons] at lt ⊢
    rw [← List.length_eq_zero_iff, ← BitVec.toNat_inj, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  refine leads_branch (fun nil => ?_) fun more => ?_
  · obtain rfl := single.mp nil
    have mask : 18446744073709551615#64 >>> 32 = 4294967295#64 := by decide
    go_run
    rw [mask]
    refine leads_branch (fun last => ?_) fun other => ?_
    · go_run
      go_call lib.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
      · rw [bytes]
      · exact one.hash
      · exact gl.zeroHash
      · rw [bytes, List.length_replicate]
      by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        go_run 1220
        exact yes ⟨x, rfl, (btcdNull_iff _).mpr ⟨last, zero⟩⟩ _ _ (by tx_fact) (by tx_state)
      · rw [ite_eq_right zero] at eq
        go_run 1204
        refine no ?_ _ _ (by tx_fact) (by tx_state)
        rintro ⟨y, eq', null⟩
        cases eq'
        exact zero ((btcdNull_iff _).mp null).2
    · go_run 1204
      exact no (by simp [btcdNull_iff, other]) _ _ (by tx_fact) (by tx_state)
  · go_run 1204
    exact no (by simp [single.not.mp more]) _ _ (by tx_fact) (by tx_state)

end BtcLean.Impl.ISA.RV64.Chain
