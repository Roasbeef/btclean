import BtcLean.Impl.ISA.BlockRules.BodyCheck
import BtcLean.Impl.ISA.RV64.Chain.BtcdWitnessEntry
import BtcLean.Impl.ISA.RV64.Chain.BtcdWitnessErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdWitnessCompare
import BtcLean.Impl.ISA.RV64.Chain.BtcdWitnessNone
import BtcLean.Impl.ISA.RV64.Chain.Go.NewCaches
import BtcLean.Impl.ISA.RV64.Chain.Go.Verdict

/-!
  # btcd's ValidateWitnessCommitment on RV64

  btcd calls the function for a block whose first transaction is a coinbase, once
  the rules for witnesses are active.

  Checked claims:
  * `leads_btcdCheckWitness`: the function returns no error exactly if the block
    passes the rule `WitnessMalleationChecked`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs : List (Word × Nat)} {b : BtcLean.Block}

/-- This pays for the check of a block with these transactions. -/
def witnessCost (G : Program) (txs : List Tx) : Nat := calcCost G txs + 7 * G.fee

set_option maxRecDepth 65536 in
/-- ValidateWitnessCommitment gets a block. The rule is active at this height. No input
lies at the address zero. -/
theorem leads_btcdCheckWitness (libs : WitnessLibs G S) (code : WitnessCode G m)
    (ready : Ready G S r m ([(r 2 + 8#64, 8)] ++ boxCells bs) hs (G.deep + 504 + 304)
      (witnessCost G b.txs.val))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8)) (box : BlockBoxAt G S (r 10) b)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (r 10 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) (caches : List.Forall₂ (Caches G m hs) bs b.txs.val) {tx : Tx}
    {rest : List Tx} (txs : b.txs.val = tx :: rest) (base : tx.Coinbase) (null : ¬S.I 0#64)
    {start height : Nat} (active : start ≤ height) :
    Leads G.p G.lib ⟨btcdRV64CheckWitnessBase, r, m⟩ (Returned G ⟨btcdRV64CheckWitnessBase, r, m⟩
      ([(r 2 + 8#64, 8)] ++ boxCells bs) (witnessCost G b.txs.val) fun q heap =>
        Verdict (b.WitnessMalleationChecked start height) (q 10) ∧
          (b.WitnessMalleationChecked start height →
            ∃ new, NewCaches G m hs bs b.txs.val new heap)) := by
  refine leads_witnessEntry libs.lib libs.gl libs.magic code ready args box caches txs base
    fun room q heap st saved found => ?_
  have recorded : b.recordedWitnessCommitment? = tx.recordedWitnessCommitment? := by
    rw [Block.recordedWitnessCommitment?, txs, List.head?_cons, Option.bind_some]
  generalize eq : witnessCall r m bs b.txs.val hs (witnessCost G b.txs.val) = c at *
  have cr : c.r = r := by rw [← eq]; rfl
  have ctxs : c.txs = b.txs.val := by rw [← eq]; rfl
  have cbs : c.bs = bs := by rw [← eq]; rfl
  have entry : c.A = ⟨r 2, [(r 2 + 8#64, 8)] ++ boxCells bs, witnessCost G b.txs.val, m⟩ := by
    rw [← eq]; rfl
  have chs : c.hs = hs := by rw [← eq]; rfl
  have few := box.count.small
  have few' := count_le_size b
  have short : ∀ tx ∈ b.txs.val, tx.strippedSize < 2 ^ 31 ∧
      (Serialize.Codec.encode tx).length < 2 ^ 32 := fun tx mem => by
    have := tx_size_le mem
    have := b.strippedSize_le_size
    omega
  have pay : witnessCost G b.txs.val = calcCost G b.txs.val + 7 * G.fee := rfl
  have reject (no : ¬b.WitnessMalleationChecked start height) {at_ : Word} {q : Nat → Word}
      {heap : Memory} (h : WitnessError G c at_ q heap) : Leads G.p G.lib ⟨at_, q, heap⟩
        (Returned G ⟨btcdRV64CheckWitnessBase, r, m⟩ ([(r 2 + 8#64, 8)] ++ boxCells bs)
          (witnessCost G b.txs.val) fun q heap =>
            Verdict (b.WitnessMalleationChecked start height) (q 10) ∧
              (b.WitnessMalleationChecked start height →
                ∃ new, NewCaches G m hs bs b.txs.val new heap)) := by
    unfold WitnessError at h
    rw [entry, cr] at h
    exact h.mono fun s back => back.imp fun q heap bad => ⟨.no no bad, fun yes => absurd yes no⟩
  have accept (yes : b.WitnessMalleationChecked start height) {more : List (Word × Nat)} {k : Nat}
      {q u : Nat → Word} {heap : Memory} {x : Word} (st : WitnessState G S c more k q heap)
      (back : x = c.r 1) (top : u 2 = c.sp + 304#64) (thread : u 27 = G.thread)
      (nil : u 10 = 0#64) : Leads G.p G.lib ⟨x &&& 18446744073709551614#64, u, heap⟩
        (Returned G ⟨btcdRV64CheckWitnessBase, r, m⟩ ([(r 2 + 8#64, 8)] ++ boxCells bs)
          (witnessCost G b.txs.val) fun q heap =>
            Verdict (b.WitnessMalleationChecked start height) (q 10) ∧
              (b.WitnessMalleationChecked start height →
                ∃ new, NewCaches G m hs bs b.txs.val new heap)) := by
    have done := room.leave (pc := btcdRV64CheckWitnessBase) (x := x) (q := u)
      (out := fun q heap => q 10 = 0#64 ∧ ∃ new, NewCaches G c.A.mem c.hs c.bs c.txs new heap)
      st.now .refl back top thread ⟨nil, more, st.boxes.fresh, st.boxes.caches⟩
    rw [entry, cr, chs, cbs, ctxs] at done
    exact done.mono fun s back => back.imp fun q heap ⟨nil, new⟩ => ⟨.yes yes nil, fun _ => new⟩
  cases none : tx.recordedWitnessCommitment? with
  | none =>
    rw [none] at found recorded
    have rule := Block.witnessMalleationChecked_of_le_of_isNone (segwitHeight := start)
      (height := height) b recorded
    obtain ⟨now, boxes, ⟨jumps, code, merkle, sizes⟩, top, thread, back, self⟩ := st
    have frame := room.frame
    have args := room.args
    have still := now.world.still
    have skirts := now.skirts
    have found : q 13 = 0#64 := found
    go_run
    go_boxes leads_blockTransactions (b := b) with q heap ⟨list, count, cap, _⟩
    · rwa [cr]
    go_run 818
    rw [cr] at list
    refine leads_witnessNone code still (txs := b.txs.val) (k := 0) ?_ (by tx_fact) (by simp) few
      (by tx_fact) (fun data u top thread => ?_) fun plain u top thread => ?_
    · simp only [↓readPut]
      exact box.txs
    all_goals simp only [↓readPut] at top thread
    · exact reject (rule.not.mpr data) (witnessError_data (more := []) libs.rt libs.gl room
        (by witness_state))
    · go_run
      exact accept (rule.mpr plain) (q := u) (by witness_state) (by tx_fact) (by tx_fact)
        (by tx_fact) (by tx_fact)
  | some v =>
    rw [none] at found recorded
    obtain ⟨at13, at11, commitment⟩ : q 13 = 1#64 ∧ q 11 = 32#64 ∧ Text G S (q 10) v.val := found
    have rule : b.WitnessMalleationChecked start height ↔ b.witnessCommits :=
      Block.witnessMalleationChecked_of_le_of_isSome (segwitHeight := start) (height := height) b
        active (by rw [recorded]; rfl)
    obtain ⟨x, single, -⟩ := (btcdCoinbase_iff tx).mp base
    have items := box.txs
    rw [txs] at items
    obtain ⟨-, -, one, -⟩ := items
    have shown := one.shown
    have own := one.own
    have shown_ := one.msg.shown
    have own_ := one.msg.own
    have ins := one.msg.ins.len
    have inputs := one.msg.inputs
    simp only [BitVec.add_assoc, addLiterals] at ins
    rw [single] at inputs
    rw [single, List.length_singleton] at ins
    obtain ⟨shownp, ownp, input, -⟩ := inputs
    have shownx := input.shown
    have ownx := input.own
    have stack := input.witness.len
    have small := input.witness.small
    have values := input.items
    simp only [BitVec.add_assoc, addLiterals] at stack
    obtain ⟨now, boxes, ⟨jumps, code, merkle, sizes⟩, top, thread, back, self⟩ := st
    have frame := room.frame
    have args := room.args
    have still := now.world.still
    have skirts := now.skirts
    go_run
    have one_item : BitVec.ofNat 64 x.witness.val.length + 18446744073709551615#64 = 0#64 ↔
        x.witness.val.length = 1 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
    refine leads_branch (fun alone => ?_) fun many => ?_
    swap
    · refine reject (rule.not.mpr (not_commits txs (reserved_none single
        (one_item.not.mp many)))) (witnessError_count (more := []) libs.rt libs.gl room
        (by witness_state))
    obtain ⟨item, only⟩ := List.length_eq_one_iff.mp (one_item.mp alone)
    rw [only] at values
    obtain ⟨showni, owni, ⟨slice, text⟩, -⟩ := values
    have len := slice.len
    have small' := slice.small
    have wide : BitVec.ofNat 64 item.val.length + 18446744073709551584#64 = 0#64 ↔
        item.val.length = 32 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
    go_run
    refine leads_branch (fun full => ?_) fun other => ?_
    swap
    · have none' : tx.witnessReservedValue? = Option.none := by
        rw [reserved_one single only, Bytes.ofListExact?, dite_eq_right (wide.not.mp other)]
      exact reject (rule.not.mpr (not_commits txs none')) (witnessError_size (more := []) libs.rt
        libs.gl room (by witness_state))
    replace full := wide.mp full
    have value : tx.witnessReservedValue? = some ⟨item.val, full⟩ := by
      rw [reserved_one single only, Bytes.ofListExact?, dite_eq_left full]
    rw [commits_iff txs none value] at rule
    go_run 154
    refine leads_witnessHash (c := c) (more := []) (e := 4 * G.fee) (b := b) (d := q 10)
      (p := S.data (S.data (S.data (S.data (S.data (S.data (S.data (r 10 + 72#64))) + 8#64)) +
        64#64)))
      (v := v) (w := ⟨item.val, full⟩) libs room (by rwa [cr]) ctxs (by rwa [cr, cbs, ctxs])
      (by rw [ctxs, txs]; exact Nat.succ_pos _) (by rw [ctxs]; omega) (by rwa [ctxs])
      (by rw [ctxs]; witness_state)
      commitment text (by tx_fact) (by tx_fact) (by tx_fact) ?_ ?_
    · intro bad more u heap h st held shown some far at10 at11 data len
      rw [ctxs] at bad
      have own : Within S.I (q 10, 32) := v.2 ▸ commitment.own
      have shown' : Shown G.p.readable 1 (q 10, 32) := v.2 ▸ commitment.shown
      refine reject (rule.not.mpr bad) (witnessError_mismatch libs.rt libs.sort libs.gl room st own
        shown' ?_ held shown some far at10 at11 data len)
      exact fun zero => null (own 0#64 (by
        rw [zero]
        exact show (0#64 - 0#64).toNat < 32 by decide))
    · intro same more u heap st
      rw [ctxs] at same
      obtain ⟨now, boxes, ⟨jumps, code, merkle, sizes⟩, top, thread, back, self⟩ := st
      have still := now.world.still
      have skirts := now.skirts
      go_run
      exact accept (rule.mpr same) (q := u) (by witness_state) (by tx_fact) (by tx_fact)
        (by tx_fact) (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain
