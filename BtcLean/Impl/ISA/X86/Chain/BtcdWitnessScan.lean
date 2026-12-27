import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.RV64.Chain.Go.SliceStep
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockFirst
import BtcLean.Impl.ISA.X86.Chain.Go.SliceMask
import BtcLean.Impl.ISA.X86.Chain.Go.WitnessMagic
import BtcLean.Impl.ISA.X86.Chain.WitnessScan

/-!
  # The walk over the outputs in btcd's ExtractWitnessCommitment on x86-64

  Checked claims:
  * `leads_witnessScan`: the walk finds the last commitment.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Text TxAt count_shift count_lt)
open BtcLean.Impl.ISA.RV64.Chain (length_pred)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The registers return this commitment. RDI has the flag, and RAX and RBX have
the slice. -/
def ReturnsCommitment (G : Program) (S : Given) (q : Nat → Word) : Option (Bytes 32) → Prop
  | none => q 7 = 0#64
  | some c => q 7 = 1#64 ∧ q 3 = 32#64 ∧ Text G.base S (q 0) c.val

variable {G : Program} {S : Given} {u r : Nat → Word} {m start : Memory} {tx : Tx}
  {cost : Nat} {a pc fs : Word} {f g : Flags}

/-- The capacity behind the first six bytes. -/
private theorem less_six {n : Nat} (le : 6 ≤ n) :
    BitVec.ofNat 64 n + 18446744073709551610#64 = BitVec.ofNat 64 (n - 6) := by
  rw [← gap_ge le, BitVec.sub_eq_add_neg]
  rfl

set_option maxRecDepth 65536 in
/-- The walk starts at the output with the index `j - 1`. -/
theorem leads_witnessScan (lib : BlockLibrary G) (magic : WitnessMagic G S)
    (ready : Ready G S u start [(u 4 + 8#64, 8)] [] (G.deep + 56) cost)
    (at_ : TxAt G.base S a tx) {j : Nat} (le : j ≤ tx.body.outputs.val.length)
    (st : WitnessScan G S u start cost a r m) (at2 : r 2 = a)
    (at6 : r 6 = BitVec.ofNat 64 j + 18446744073709551615#64) :
    Leads G.p G.lib ⟨0x7b500f#64, r, g, m, fs⟩ (Returned G ⟨pc, u, f, start, fs⟩
      [(u 4 + 8#64, 8)] cost fun q _ =>
        ReturnsCommitment G S q (lastCommitment (tx.body.outputs.val.take j))) := by
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have within := at_.own
  have len := at_.outs.len
  have small := at_.outs.small
  have rows := at_.outputs
  simp only [BitVec.add_assoc, addLiterals] at len
  induction j generalizing r m g with
  | zero =>
    obtain ⟨now, code, mid, self⟩ := st
    xgo_resume 48
    xgo_run
    xgo_return
    rfl
  | succ j ih =>
    rw [length_pred] at at6
    have lt : j < tx.body.outputs.val.length := le
    obtain ⟨now, code, mid, self⟩ := st
    xgo_resume 48
    obtain ⟨shown', inside, one⟩ := rows.at_ lt
    rw [← count_shift] at shown' inside one
    replace shown' : Shown (reads G.p) 8 _ := shown'
    have shownx : Shown (reads G.p) 8 _ := one.shown
    have ownx := one.own
    have size := one.script.1.len
    have short := one.script.1.small
    obtain ⟨cap, space, fit, bound⟩ := one.script.1.room
    have text := one.script.2
    have ptr := magic.data
    have six := magic.size
    have ownm := magic.own
    have shownm := magic.shown
    simp only [BitVec.add_assoc, addLiterals] at size space
    have pos : ¬(BitVec.ofNat 64 j).toInt < 0 :=
      (count_lt (b := 0) (by omega) (by decide)).not.mpr (by omega)
    xgo_run
    rw [ite_eq_right pos]
    xgo_run
    rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    xgo_run
    rw [lastCommitment_succ lt]
    set o := tx.body.outputs.val[j]
    set d := S.data (S.data (a + 32#64) + BitVec.ofNat 64 j <<< 3)
    have int : (BitVec.ofNat 64 o.scriptPubKey.code.val.length).toInt =
        o.scriptPubKey.code.val.length := by
      rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
    rw [int]
    refine leads_branch (fun few => ?_) fun long => ?_
    · xgo_run 143
      rw [commitment_none fun h => by omega, Option.none_or]
      exact ih lt.le (by xscan_state) (by xtx_fact) (by xtx_fact)
    · xgo_run
      rw [int, ite_eq_left (by omega)]
      have six : (o.scriptPubKey.code.val.take 6).length = 6 := by
        rw [List.length_take]
        omega
      have front : Text G.base S (S.data (d + 8#64)) (o.scriptPubKey.code.val.take 6) :=
        Text.left (ys := o.scriptPubKey.code.val.drop 6) (by rwa [List.take_append_drop])
      have back' : Text G.base S (S.data (d + 8#64) + 6#64) (o.scriptPubKey.code.val.drop 6) := by
        have := Text.right (xs := o.scriptPubKey.code.val.take 6)
          (ys := o.scriptPubKey.code.val.drop 6) (by rwa [List.take_append_drop])
        rwa [six] at this
      xgo_run
      xgo_call lib.texts (o.scriptPubKey.code.val.take 6) commitmentHeader with q heap eq
      · rw [six]
      · exact magic.text
      · rw [six]; rfl
      by_cases head : o.scriptPubKey.code.val.take 6 = commitmentHeader
      · rw [ite_eq_left head] at eq
        obtain ⟨c, some, value⟩ := commitment_some (by omega) head
        rw [some, Option.some_or]
        xgo_run
        rw [ite_eq_right (by rw [eq]; decide)]
        xgo_run
        rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
        xgo_run
        rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
        xgo_run
        xgo_return
        have text : Text G.base S (S.data (d + 8#64) + 6#64) c.val := by
          rw [value]
          exact Text.left (ys := (o.scriptPubKey.code.val.drop 6).drop 32)
            (by rwa [List.take_append_drop])
        refine ⟨by xtx_fact, by xtx_fact, ?_⟩
        simp only [↓readPut]
        rwa [less_six (by omega), kept_mask (by omega) (by omega)]
      · rw [ite_eq_right head] at eq
        rw [commitment_none fun h => head h.2, Option.none_or]
        xgo_run
        rw [ite_eq_left (by rw [eq])]
        xgo_run 143
        exact ih lt.le (by xscan_state) (by xtx_fact) (by xtx_fact)

end BtcLean.Impl.ISA.X86.Chain
