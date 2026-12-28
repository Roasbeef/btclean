import BtcLean.Impl.ISA.RV64.Chain.Go.Compare
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.RV64.Chain.Go.SliceStep
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.WitnessMagic
import BtcLean.Impl.ISA.RV64.Chain.StoreAt
import BtcLean.Impl.ISA.RV64.Chain.TxState
import BtcLean.Impl.ISA.RV64.Chain.WitnessScan

/-!
  # The walk over the outputs in btcd's ExtractWitnessCommitment on RV64

  Checked claims:
  * `leads_witnessScan`: the walk finds the last commitment.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The registers return this commitment. X13 has the flag, and X10 and X11 have
the slice. -/
def ReturnsCommitment (G : Program) (S : Given) (q : Nat → Word) : Option (Bytes 32) → Prop
  | none => q 13 = 0#64
  | some c => q 13 = 1#64 ∧ q 11 = 32#64 ∧ Text G S (q 10) c.val

variable {G : Program} {S : Given} {u r : Nat → Word} {m start : Memory} {tx : Tx}
  {writes : List (Word × Nat)} {cost : Nat} {a pc : Word}

set_option maxRecDepth 65536 in
/-- The walk starts at the output with the index `j - 1`. -/
theorem leads_witnessScan (lib : BlockLibrary G) (magic : WitnessMagic G S)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551560#64, 56))
    (thread' : u 27 = G.thread) (link' : (u 1).toNat % 2 = 0)
    (at_ : TxAt G S a tx) {j : Nat} (le : j ≤ tx.body.outputs.val.length)
    (st : WitnessScan G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551560#64) a (u 1) r m)
    (at5 : r 5 = a) (at6 : r 6 = BitVec.ofNat 64 j + 18446744073709551615#64) :
    Leads G.p G.lib ⟨0x2ecfd6#64, r, m⟩ (Returned G ⟨pc, u, start⟩ writes cost fun q _ =>
      ReturnsCommitment G S q (lastCommitment (tx.body.outputs.val.take j))) := by
  have shown := at_.shown
  have within := at_.own
  have len := at_.outs.len
  have small := at_.outs.small
  have rows := at_.outputs
  simp only [BitVec.add_assoc, addLiterals] at len
  induction j generalizing r m with
  | zero =>
    obtain ⟨now, jumps, code, top, thread, link, self⟩ := st
    have still := now.world.still
    have skirts := now.skirts
    go_run
    go_return
    rfl
  | succ j ih =>
    rw [length_pred] at at6
    have lt : j < tx.body.outputs.val.length := le
    obtain ⟨now, jumps, code, top, thread, link, self⟩ := st
    have still := now.world.still
    have skirts := now.skirts
    obtain ⟨shown', inside, one⟩ := rows.at_ lt
    rw [← count_shift] at shown' inside one
    have shownx := one.shown
    have ownx := one.own
    have size := one.script.1.len
    have short := one.script.1.small
    obtain ⟨cap, space, fit, bound⟩ := one.script.1.room
    have text := one.script.2
    have ptr := magic.data
    have six := magic.size
    have ownm := magic.own
    have shownm := magic.shown
    have pos : ¬(BitVec.ofNat 64 j).toInt < 0 :=
      (count_lt (b := 0) (by omega) (by decide)).not.mpr (by omega)
    simp only [BitVec.add_assoc, addLiterals] at size space
    go_run
    rw [ite_eq_right pos]
    go_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    go_run
    rw [lastCommitment_succ lt]
    set o := tx.body.outputs.val[j]
    set d := S.data (S.data (a + 32#64) + BitVec.ofNat 64 j <<< 3)
    have int : (BitVec.ofNat 64 o.scriptPubKey.code.val.length).toInt =
        o.scriptPubKey.code.val.length := by
      rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
    rw [int]
    refine leads_branch (fun few => ?_) fun long => ?_
    · go_run 166
      rw [commitment_none fun h => by omega, Option.none_or]
      exact ih lt.le (by scan_state) (by tx_fact) (by tx_fact)
    · go_run
      rw [int, ite_eq_left (by omega)]
      have six : (o.scriptPubKey.code.val.take 6).length = 6 := by
        rw [List.length_take]
        omega
      have front : Text G S (S.data (d + 8#64)) (o.scriptPubKey.code.val.take 6) :=
        Text.left (ys := o.scriptPubKey.code.val.drop 6) (by rwa [List.take_append_drop])
      have back : Text G S (S.data (d + 8#64) + 6#64) (o.scriptPubKey.code.val.drop 6) := by
        have := Text.right (xs := o.scriptPubKey.code.val.take 6)
          (ys := o.scriptPubKey.code.val.drop 6) (by rwa [List.take_append_drop])
        rwa [six] at this
      go_run
      go_call lib.texts (o.scriptPubKey.code.val.take 6) commitmentHeader with q heap eq
      · rw [six]
      · exact magic.text
      · rw [six]; rfl
      by_cases head : o.scriptPubKey.code.val.take 6 = commitmentHeader
      · rw [ite_eq_left head] at eq
        obtain ⟨c, some, value⟩ := commitment_some (by omega) head
        rw [some, Option.some_or]
        go_run
        rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
        go_run
        rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
        go_run
        go_return
        have text : Text G S (S.data (d + 8#64) + 6#64) c.val := by
          rw [value]
          exact Text.left (ys := (o.scriptPubKey.code.val.drop 6).drop 32)
            (by rwa [List.take_append_drop])
        have less : 6#64 - BitVec.ofNat 64 cap = 0#64 - BitVec.ofNat 64 (cap - 6) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        refine ⟨rfl, rfl, ?_⟩
        simp only [↓readPut]
        rwa [less, ones_negative (by omega) (by omega), BitVec.and_allOnes]
      · rw [ite_eq_right head] at eq
        rw [commitment_none fun h => head h.2, Option.none_or]
        go_run 166
        exact ih lt.le (by scan_state) (by tx_fact) (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain
