import BtcLean.Impl.ISA.X86.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.X86.Chain.BtcdExtractWitness
import BtcLean.Impl.ISA.X86.Chain.Go.BoxTactic
import BtcLean.Impl.ISA.X86.Chain.WitnessState

/-!
  # The start of btcd's ValidateWitnessCommitment on x86-64

  Checked claims:
  * `leads_witnessEntry`: the function sets up its frame and asks for the
    commitment of the first transaction.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Caches boxCells count_ne_zero)
open BtcLean.Impl.ISA.RV64.Chain (coinbase_slots coinbaseCommitment)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs : List (Word × Nat)} {cost : Nat} {b : BtcLean.Block} {f : Flags} {fs : Word}

/-- The run that a call with these registers and this memory starts. -/
abbrev witnessCall (r : Nat → Word) (m : Memory) (bs : List Word) (txs : List Tx)
    (hs : List (Word × Nat)) (cost : Nat) : SanityCall :=
  ⟨r, m, [(r 4 + 8#64, 8)] ++ boxCells bs, cost, bs, txs, hs⟩

set_option maxRecDepth 65536 in
/-- The function returns to `0x7b518c` from the search for a commitment. -/
theorem leads_witnessEntry {post : State → Prop} (lib : BlockLibrary G)
    (gl : Globals G S) (magic : WitnessMagic G S) (code : WitnessCode G m)
    (ready : Ready G S r m ([(r 4 + 8#64, 8)] ++ boxCells bs) hs (G.deep + 520 + 312) cost)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) (box : BlockBoxAt G S (r 0) b)
    (caches : List.Forall₂ (Caches G.base m hs) bs b.txs.val) {tx : Tx} {rest : List Tx}
    (txs : b.txs.val = tx :: rest) (base : tx.Coinbase)
    (next : WitnessRoom G (witnessCall r m bs b.txs.val hs cost) → ∀ q g heap,
      WitnessState G S (witnessCall r m bs b.txs.val hs cost) [] cost q heap →
      readLE heap (r 4 + 18446744073709551528#64) 8 = S.data (S.data (r 0 + 72#64)) →
      ReturnsCommitment G S q tx.recordedWitnessCommitment? →
      Leads G.p G.lib ⟨0x7b518c#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64CheckWitnessBase, r, f, m, fs⟩ post := by
  obtain ⟨code, merkle, sizes⟩ := code
  have entered := ready.enter_boxes (d := G.deep + 520) (n := 312) caches (by omega) (by decide) rfl
  xgo_start 304
  simp only [subLiteral] at entered
  have fa : Away (r 4 + 18446744073709551304#64, 312) [(r 4 + 8#64, 8), (r 4, 8)] :=
    away_cons (away _ (.head _)) (away_cons
      (away _ (.tail _ (List.mem_append_right _ (.head _)))) away_nil)
  have cells : Away (r 4, 8) (boxCells bs) := fun s mem => clear s (.tail _ mem)
  clear now away clear
  obtain ⟨now, boxes⟩ := entered
  replace skirts := now.skirts
  have len := box.count.len
  have small := box.count.small
  have items := box.txs
  rw [txs] at items
  obtain ⟨shown0, inside0, one, -⟩ := rows_cons items
  have shown : Shown (reads G.p) 8 _ := one.shown
  have own := one.own
  have shown_ : Shown (reads G.p) 8 _ := one.msg.shown
  have own_ := one.msg.own
  have ins := one.msg.ins.len
  have few := one.msg.ins.small
  simp only [BitVec.add_assoc, addLiterals] at ins
  obtain ⟨x, single, null⟩ := (coinbase_slots tx).mp base
  rw [single, List.length_singleton] at ins
  have some : BitVec.ofNat 64 b.txs.val.length ≠ 0#64 := count_ne_zero small (by simp [txs])
  xgo_run
  xgo_boxes leads_blockTransactions (b := b) with q heap ⟨list, count, cap, _⟩
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  xgo_boxes leads_blockTransactions (b := b) with q heap ⟨list, count, cap, _⟩
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  xgo_boxes leads_extractWitness (tx := tx) with q heap found
  rw [coinbaseCommitment, ite_eq_left base] at found
  exact next ⟨frame, args, below, top, link, thread, ⟨low_zero, high_zero⟩, cells⟩ _ _ _
    (by xwitness_state) (by xtx_fact) found

end BtcLean.Impl.ISA.X86.Chain
