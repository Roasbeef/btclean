import BtcLean.Impl.ISA.RV64.Chain.BtcdCheckWitness
import BtcLean.Impl.ISA.X86.Chain.BtcdWitnessCompare
import BtcLean.Impl.ISA.X86.Chain.BtcdWitnessEntry
import BtcLean.Impl.ISA.X86.Chain.BtcdWitnessErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdWitnessNone
import BtcLean.Impl.ISA.X86.Chain.Go.Verdict

/-!
  # btcd's ValidateWitnessCommitment on x86-64

  btcd calls the function for a block whose first transaction is a coinbase, once
  the rules for witnesses are active.

  Checked claims:
  * `leads_validateWitness`: the function returns no error exactly if the block
    passes the rule `WitnessMalleationChecked`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Caches NewCaches Text boxCells)
open BtcLean.Impl.ISA.RV64.Chain (coinbase_slots)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs : List (Word × Nat)} {b : BtcLean.Block} {f : Flags} {fs : Word}

/-- This pays for the check of a block with these transactions. -/
def witnessCost (G : Program) (txs : List Tx) : Nat := calcCost G txs + 7 * G.fee

set_option maxRecDepth 65536 in
/-- ValidateWitnessCommitment gets a block. The rule is active at this height. No input
lies at the address zero. -/
theorem leads_validateWitness (libs : WitnessLibs G S) (code : WitnessCode G m)
    (ready : Ready G S r m ([(r 4 + 8#64, 8)] ++ boxCells bs) hs (G.deep + 520 + 312)
      (witnessCost G b.txs.val))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) (box : BlockBoxAt G S (r 0) b)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (r 0 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) (caches : List.Forall₂ (Caches G.base m hs) bs b.txs.val) {tx : Tx}
    {rest : List Tx} (txs : b.txs.val = tx :: rest) (base : tx.Coinbase) (null : ¬S.I 0#64)
    {start height : Nat} (active : start ≤ height) :
    Leads G.p G.lib ⟨btcdAMD64CheckWitnessBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CheckWitnessBase, r, f, m, fs⟩
        ([(r 4 + 8#64, 8)] ++ boxCells bs) (witnessCost G b.txs.val) fun q heap =>
          Verdict (b.WitnessMalleationChecked start height) (q 0) ∧
            (b.WitnessMalleationChecked start height →
              ∃ new, NewCaches G.base m hs bs b.txs.val new heap)) := by
  refine leads_witnessEntry libs.lib libs.gl libs.magic code ready args box caches txs base
    fun room q g heap st saved found => ?_
  have recorded : b.recordedWitnessCommitment? = tx.recordedWitnessCommitment? := by
    rw [Block.recordedWitnessCommitment?, txs, List.head?_cons, Option.bind_some]
  have few := box.count.small
  have few' := count_le_size b
  have short : ∀ tx ∈ b.txs.val, tx.strippedSize < 2 ^ 31 ∧
      (Serialize.Codec.encode tx).length < 2 ^ 32 := fun tx mem => by
    have := tx_size_le mem
    have := b.strippedSize_le_size
    omega
  have pay : witnessCost G b.txs.val = calcCost G b.txs.val + 7 * G.fee := rfl
  have reject (no : ¬b.WitnessMalleationChecked start height) {s : State}
      (h : Leads G.p G.lib s (Returned G ⟨btcdAMD64CheckWitnessBase, r, f, m, fs⟩
        ([(r 4 + 8#64, 8)] ++ boxCells bs) (witnessCost G b.txs.val) fun q _ =>
          q 0 = ruleErrorTable)) :
      Leads G.p G.lib s (Returned G ⟨btcdAMD64CheckWitnessBase, r, f, m, fs⟩
        ([(r 4 + 8#64, 8)] ++ boxCells bs) (witnessCost G b.txs.val) fun q heap =>
          Verdict (b.WitnessMalleationChecked start height) (q 0) ∧
            (b.WitnessMalleationChecked start height →
              ∃ new, NewCaches G.base m hs bs b.txs.val new heap)) :=
    h.mono fun s back => back.imp fun q heap bad => ⟨.no no bad, fun yes => absurd yes no⟩
  cases none : tx.recordedWitnessCommitment? with
  | none =>
    rw [none] at found recorded
    have rule := Block.witnessMalleationChecked_of_le_of_isNone (segwitHeight := start)
      (height := height) b recorded
    witness_open room st
    dsimp only at *
    have none' : q 7 = 0#64 := found
    xgo_run
    xgo_boxes leads_blockTransactions (b := b) with q heap ⟨list, count, cap, _⟩
    xgo_run 1160
    refine leads_witnessNone code still few b.txs.val (i := 0) (by simp) (by xtx_fact)
      (by xtx_fact) (rows_first (by simpa only [↓readPut, readKnown, list] using box.txs))
      (fun data u g kept => ?_) fun plain u g kept => ?_
    all_goals
      have at4 : u 4 = _ := kept 4 (by decide)
      have at5 : u 5 = _ := kept 5 (by decide)
      have at14 : u 14 = _ := kept 14 (by decide)
      have at46 : u 46 = _ := kept 46 (by decide)
      have at47 : u 47 = _ := kept 47 (by decide)
      have at48 : u 48 = _ := kept 48 (by decide)
    all_goals simp only [↓readPut] at at4 at5 at14 at46 at47 at48
    · exact reject (rule.not.mpr data) (witnessError_data (more := []) libs.rt libs.gl room
        (by xwitness_state))
    · xgo_run
      xgo_return
      exact ⟨.yes (rule.mpr plain) (by xtx_fact), fun _ => ⟨_, boxes.fresh, boxes.caches⟩⟩
  | some v =>
    rw [none] at found recorded
    obtain ⟨at7, at3, commitment⟩ : q 7 = 1#64 ∧ q 3 = 32#64 ∧ Text G.base S (q 0) v.val := found
    have rule : b.WitnessMalleationChecked start height ↔ b.witnessCommits :=
      Block.witnessMalleationChecked_of_le_of_isSome (segwitHeight := start) (height := height) b
        active (by rw [recorded]; rfl)
    obtain ⟨x, single, -⟩ := (coinbase_slots tx).mp base
    have items := box.txs
    rw [txs] at items
    obtain ⟨-, -, one, -⟩ := rows_cons items
    have shown : Shown (reads G.p) 8 _ := one.shown
    have own := one.own
    have shown_ : Shown (reads G.p) 8 _ := one.msg.shown
    have own_ := one.msg.own
    have ins := one.msg.ins.len
    have inputs := one.msg.inputs
    simp only [BitVec.add_assoc, addLiterals] at ins
    rw [single] at inputs
    rw [single, List.length_singleton] at ins
    obtain ⟨shownp, ownp, input, -⟩ := rows_cons inputs
    have shownx : Shown (reads G.p) 8 _ := input.shown
    have ownx := input.own
    have stack := input.witness.len
    have small := input.witness.small
    have values := input.items
    simp only [BitVec.add_assoc, addLiterals] at stack
    witness_open room st
    dsimp only at *
    xgo_run
    have one_item : BitVec.ofNat 64 x.witness.val.length = 1#64 ↔ x.witness.val.length = 1 := by
      rw [← BitVec.toNat_inj]
      simp only [BitVec.toNat_ofNat]
      omega
    by_cases alone : BitVec.ofNat 64 x.witness.val.length = 1#64
    swap
    · rw [ite_eq_right alone]
      exact reject (rule.not.mpr (not_commits txs (reserved_none single
        (one_item.not.mp alone)))) (witnessError_count (more := []) libs.rt libs.gl room
        (by xwitness_state))
    rw [ite_eq_left alone]
    obtain ⟨item, only⟩ := List.length_eq_one_iff.mp (one_item.mp alone)
    rw [only] at values
    obtain ⟨showni, owni, ⟨slice, text⟩, -⟩ := rows_cons values
    have len := slice.len
    have small' := slice.small
    have wide : BitVec.ofNat 64 item.val.length = 32#64 ↔ item.val.length = 32 := by
      rw [← BitVec.toNat_inj]
      simp only [BitVec.toNat_ofNat]
      omega
    xgo_run
    by_cases full : BitVec.ofNat 64 item.val.length = 32#64
    swap
    · rw [ite_eq_right full]
      have none' : tx.witnessReservedValue? = Option.none := by
        rw [reserved_one single only, Bytes.ofListExact?, dite_eq_right (wide.not.mp full)]
      exact reject (rule.not.mpr (not_commits txs none')) (witnessError_size (more := []) libs.rt
        libs.gl room (by xwitness_state))
    rw [ite_eq_left full]
    replace full := wide.mp full
    have value : tx.witnessReservedValue? = some ⟨item.val, full⟩ := by
      rw [reserved_one single only, Bytes.ofListExact?, dite_eq_left full]
    rw [commits_iff txs none value] at rule
    xgo_run 237
    have paid : calcCost G (witnessCall r m bs b.txs.val hs (witnessCost G b.txs.val)).txs =
        calcCost G b.txs.val := rfl
    refine leads_witnessHash (c := witnessCall r m bs b.txs.val hs (witnessCost G b.txs.val))
      (more := []) (e := 4 * G.fee) (b := b) (d := q 0)
      (p := S.data (S.data (S.data (S.data (S.data (S.data (S.data (r 0 + 72#64))) + 8#64)) +
        64#64)))
      (v := v) (w := ⟨item.val, full⟩) libs room box rfl at_bs
      (by simp only [txs]; exact Nat.succ_pos _) (by dsimp only; omega) short
      (by xwitness_state) commitment text (by xtx_fact) (by xtx_fact) (by xtx_fact) ?_ ?_
    · intro bad more u g heap h st held shown some far at0 at3 data len
      have own : Within S.I (q 0, 32) := v.2 ▸ commitment.own
      have shown' : Shown (reads G.p) 1 (q 0, 32) := v.2 ▸ commitment.shown
      refine reject (rule.not.mpr bad) (witnessError_mismatch libs.rt libs.sort libs.gl room st own
        shown' ?_ held shown some far at0 at3 data len)
      exact fun zero => null (own 0#64 (by
        rw [zero]
        exact show (0#64 - 0#64).toNat < 32 by decide))
    · intro same more u g heap st
      clear * - st room rule same
      witness_open room st
      dsimp only at *
      xgo_run
      xgo_return
      exact ⟨.yes (rule.mpr same) (by xtx_fact), fun _ => ⟨_, boxes.fresh, boxes.caches⟩⟩

end BtcLean.Impl.ISA.X86.Chain
