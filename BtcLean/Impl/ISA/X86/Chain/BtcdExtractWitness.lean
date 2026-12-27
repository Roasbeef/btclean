import BtcLean.Impl.ISA.RV64.Chain.BtcdExtractWitness
import BtcLean.Impl.ISA.X86.Chain.BtcdWitnessScan

/-!
  # btcd's ExtractWitnessCommitment on x86-64

  Checked claims:
  * `leads_extractWitness`: the function returns the last commitment in the
    outputs of a coinbase transaction. For other transactions it returns none.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given BoxAt)
open BtcLean.Impl.ISA.RV64.Chain (null_parts coinbase_slots coinbaseCommitment)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- ExtractWitnessCommitment from its first instruction to its return. -/
theorem leads_extractWitness (lib : BlockLibrary G) (gl : Globals G S) (magic : WitnessMagic G S)
    (code : Linked G.p BtcdWitnessAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 56) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) {tx : Tx}
    (box : BoxAt G.base S (r 0) tx) :
    Leads G.p G.lib ⟨btcdAMD64ExtractWitnessBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ExtractWitnessBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] 0 fun q _ =>
        ReturnsCommitment G S q (coinbaseCommitment tx)) := by
  have shown0 : Shown (reads G.p) 8 _ := box.shown
  have own0 := box.own
  have at_ := box.msg
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have within := at_.own
  have len := at_.ins.len
  have lt := at_.ins.small
  have rows := at_.inputs
  have outs := at_.outs.len
  simp only [BitVec.add_assoc, addLiterals] at len outs
  unfold coinbaseCommitment
  have iff := coinbase_slots tx
  have entered := ready
  xgo_start 48
  xgo_run
  refine leads_branch (fun one => ?_) fun two => ?_
  · obtain ⟨x, single⟩ := (single_slot lt).mp one
    rw [single] at rows
    obtain ⟨shownp, insidep, one, -⟩ := rows_cons rows
    have vout := one.index
    have bytes : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
    have shownx : Shown (reads G.p) 8 _ := one.shown
    have ownx := one.own
    xgo_run
    simp only [last_index]
    refine leads_branch (fun last => ?_) fun other => ?_
    · xgo_run
      xgo_call lib.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
      · rw [bytes]
      · exact one.hash
      · exact gl.zeroHash
      · rw [bytes, List.length_replicate]
      by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        rw [ite_eq_left (iff.mpr ⟨x, single, (null_parts _).mpr ⟨last, zero⟩⟩),
          ← lastCommitment_outputs, ← List.take_length (l := tx.body.outputs.val)]
        xgo_run
        rw [ite_eq_left (by rw [flip_byte, eq]; decide)]
        xgo_run 143
        exact leads_witnessScan lib magic entered at_ le_rfl (by xscan_state) (by xtx_fact)
          (by xtx_fact)
      · rw [ite_eq_right zero] at eq
        rw [ite_eq_right fun h => by
          obtain ⟨y, eq', null⟩ := iff.mp h
          obtain rfl := List.singleton_injective (single.symm.trans eq')
          exact zero ((null_parts _).mp null).2]
        xgo_run
        rw [ite_eq_right (by rw [flip_byte, eq]; decide)]
        xgo_run
        xgo_return
        rfl
    · rw [ite_eq_right fun h => by
        obtain ⟨y, eq', null⟩ := iff.mp h
        obtain rfl := List.singleton_injective (single.symm.trans eq')
        exact other ((null_parts _).mp null).1]
      xgo_run
      xgo_return
      rfl
  · rw [ite_eq_right fun h => by
      obtain ⟨y, eq', -⟩ := iff.mp h
      exact two ((single_slot lt).mpr ⟨y, eq'⟩)]
    xgo_run
    xgo_return
    rfl

end BtcLean.Impl.ISA.X86.Chain
