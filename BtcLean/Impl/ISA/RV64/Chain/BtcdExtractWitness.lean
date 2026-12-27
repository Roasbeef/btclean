import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockFirst
import BtcLean.Impl.ISA.RV64.Chain.BtcdWitnessScan

/-!
  # btcd's ExtractWitnessCommitment on RV64

  Checked claims:
  * `leads_extractWitness`: the function returns the last commitment in the
    outputs of a coinbase transaction. For other transactions it returns none.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

open Classical in
/-- What the function returns for a transaction. -/
noncomputable def coinbaseCommitment (tx : Tx) : Option (Bytes 32) :=
  if tx.Coinbase then tx.recordedWitnessCommitment? else none

set_option maxRecDepth 65536 in
/-- ExtractWitnessCommitment from its first instruction to its return. -/
theorem leads_extractWitness (lib : BlockLibrary G) (gl : Globals G S) (magic : WitnessMagic G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdWitnessRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8)] [] (G.deep + 56) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8)) {tx : Tx}
    (box : BoxAt G S (r 10) tx) :
    Leads G.p G.lib ⟨btcdRV64ExtractWitnessBase, r, m⟩
      (Returned G ⟨btcdRV64ExtractWitnessBase, r, m⟩ [(r 2 + 8#64, 8)] 0 fun q _ =>
        ReturnsCommitment G S q (coinbaseCommitment tx)) := by
  have shown0 := box.shown
  have own0 := box.own
  have at_ := box.msg
  have shown := at_.shown
  have within := at_.own
  have len := at_.ins.len
  have lt := at_.ins.small
  have rows := at_.inputs
  have outs := at_.outs.len
  simp only [BitVec.add_assoc, addLiterals] at len outs
  unfold coinbaseCommitment
  have iff := btcdCoinbase_iff tx
  go_start 56
  go_run
  refine leads_branch (fun one => ?_) fun two => ?_
  · obtain ⟨x, single⟩ := (single_slot lt).mp one
    rw [single] at rows
    obtain ⟨shownp, insidep, one, -⟩ := rows
    have vout := one.index
    have bytes : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
    have shownx := one.shown
    have ownx := one.own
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
        rw [ite_eq_left (iff.mpr ⟨x, single, (btcdNull_iff _).mpr ⟨last, zero⟩⟩),
          ← lastCommitment_outputs, ← List.take_length (l := tx.body.outputs.val)]
        go_run 166
        refine leads_witnessScan lib magic frame thread link at_ le_rfl (by scan_state) (by tx_fact)
          (by tx_fact)
      · rw [ite_eq_right zero] at eq
        rw [ite_eq_right fun h => by
          obtain ⟨y, eq', null⟩ := iff.mp h
          obtain rfl := List.singleton_injective (single.symm.trans eq')
          exact zero ((btcdNull_iff _).mp null).2]
        go_run
        go_return
        rfl
    · rw [ite_eq_right fun h => by
        obtain ⟨y, eq', null⟩ := iff.mp h
        obtain rfl := List.singleton_injective (single.symm.trans eq')
        exact other ((btcdNull_iff _).mp null).1]
      go_run
      go_return
      rfl
  · rw [ite_eq_right fun h => by
      obtain ⟨y, eq', -⟩ := iff.mp h
      exact two ((single_slot lt).mpr ⟨y, eq'⟩)]
    go_run
    go_return
    rfl

end BtcLean.Impl.ISA.RV64.Chain
