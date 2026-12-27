import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.BtcdExtractWitness
import BtcLean.Impl.ISA.RV64.Chain.WitnessState

/-!
  # The start of btcd's ValidateWitnessCommitment on RV64

  Checked claims:
  * `leads_witnessEntry`: the function sets up its frame and asks for the
    commitment of the first transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs : List (Word × Nat)} {cost : Nat} {b : BtcLean.Block}

/-- The run that a call with these registers and this memory starts. -/
def witnessCall (r : Nat → Word) (m : Memory) (bs : List Word) (txs : List Tx)
    (hs : List (Word × Nat)) (cost : Nat) : SanityCall where
  A := ⟨r 2, [(r 2 + 8#64, 8)] ++ boxCells bs, cost, m⟩
  r := r
  sp := r 2 + 18446744073709551312#64
  bs := bs
  txs := txs
  hs := hs

set_option maxRecDepth 65536 in
/-- The function returns to `0x2e9678` from the search for a commitment. -/
theorem leads_witnessEntry {post : Btcd.RiscV.State → Prop} (lib : BlockLibrary G)
    (gl : Globals G S) (magic : WitnessMagic G S) (code : WitnessCode G m)
    (ready : Ready G S r m ([(r 2 + 8#64, 8)] ++ boxCells bs) hs (G.deep + 504 + 304) cost)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8)) (box : BlockBoxAt G S (r 10) b)
    (caches : List.Forall₂ (Caches G m hs) bs b.txs.val) {tx : Tx} {rest : List Tx}
    (txs : b.txs.val = tx :: rest) (base : tx.Coinbase)
    (next : WitnessRoom G (witnessCall r m bs b.txs.val hs cost) → ∀ q heap,
      WitnessState G S (witnessCall r m bs b.txs.val hs cost) [] cost q heap →
      readLE heap ((witnessCall r m bs b.txs.val hs cost).sp + 224#64) 8 =
        S.data (S.data (r 10 + 72#64)) →
      ReturnsCommitment G S q tx.recordedWitnessCommitment? →
      Leads G.p G.lib ⟨0x2e9678#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64CheckWitnessBase, r, m⟩ post := by
  obtain ⟨jumps, code, merkle, sizes⟩ := code
  have entered := ready.enter_boxes (d := G.deep + 504) (n := 304) caches (by omega) (by decide) rfl
  go_start 304
  simp only [subLiteral] at entered
  have fa : Away (r 2 + 18446744073709551312#64, 304) [(r 2 + 8#64, 8)] := fun s mem =>
    away s (List.mem_append_left _ (List.mem_append_left (boxCells bs) mem))
  clear now away
  obtain ⟨now, boxes⟩ := entered
  replace skirts := now.skirts
  have len := box.count.len
  have small := box.count.small
  have items := box.txs
  rw [txs] at items
  obtain ⟨shown0, inside0, one, -⟩ := items
  have shown := one.shown
  have own := one.own
  have shown_ := one.msg.shown
  have own_ := one.msg.own
  have ins := one.msg.ins.len
  have few := one.msg.ins.small
  simp only [BitVec.add_assoc, addLiterals] at ins
  obtain ⟨x, single, null⟩ := (btcdCoinbase_iff tx).mp base
  rw [single, List.length_singleton] at ins
  have some : BitVec.ofNat 64 b.txs.val.length ≠ 0#64 := count_ne_zero small (by simp [txs])
  go_run
  go_boxes leads_blockTransactions (b := b) with q heap ⟨list, count, cap, _⟩
  go_run
  rw [ite_eq_right some]
  go_run
  go_boxes leads_blockTransactions (b := b) with q heap ⟨list, count, cap, _⟩
  go_run
  rw [ite_eq_right some]
  go_run
  go_boxes leads_extractWitness (tx := tx) with q heap found
  rw [coinbaseCommitment, ite_eq_left base] at found
  have link' := ‹(r 1).toNat % 2 = 0›
  refine next ⟨?_, ?_, ?_, rfl, link', ‹r 27 = G.thread›⟩ _ _ ⟨?_, ?_,
    ⟨jumps, code, merkle, sizes⟩, ?_, by tx_fact, ?_, ?_⟩ ?_ found
  all_goals
    dsimp only [witnessCall]
    try simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero]
  · exact frame
  · exact args
  · go_state
  · exact boxes
  all_goals tx_fact

end BtcLean.Impl.ISA.RV64.Chain
