import BtcLean.Consensus.CheckTransaction
import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt

/-!
  # The output values in btcd's transaction check on RV64

  CheckTransactionSanity adds the values of the outputs. It checks each value
  and each partial sum. The rule only bounds the whole sum, which is the same
  because the values are not negative there.

  Checked claims:
  * `leads_txValues`: the loop leaves early exactly when the sum is too large.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The loop over the outputs. The first `i` values have the sum `t`. When the
whole sum is too large, the function goes on at one of four errors. -/
theorem leads_txValues {post : Btcd.RiscV.State → Prop} (gl : Globals G S)
    (code : Linked G.p BtcdSanityRV64.image m) (still : Still S.I S.start m)
    {n : Nat} (small : n < 2 ^ 63) (xs : List TxOut)
    {i t : Nat} (count : i + xs.length = n) (len : r 7 = BitVec.ofNat 64 n)
    (index : r 8 = BitVec.ofNat 64 i) (total : r 9 = BitVec.ofNat 64 t)
    (low : t ≤ Consensus.maxMoney) (rows : Pointers G S (OutputAt G S) (r 6) xs)
    (bad : ¬t + (xs.map fun o => o.value.toNat).sum ≤ Consensus.maxMoney →
      ∀ q at_, at_ = 0x2f98a6#64 ∨ at_ = 0x2f9820#64 ∨ at_ = 0x2f97c4#64 ∨ at_ = 0x2f973e#64 →
        Keeps [1, 2, 27] q r → Leads G.p G.lib ⟨at_, q, m⟩ post)
    (good : t + (xs.map fun o => o.value.toNat).sum ≤ Consensus.maxMoney →
      ∀ q, Keeps [1, 2, 27] q r → Leads G.p G.lib ⟨0x2f9904#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2f9716#64, r, m⟩ post := by
  have limits : Within S.I (0x5e2ae8#64, 1200) := gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5e2ae8#64, 1200) := gl.limitsShown
  have max : readLE S.start 0x5e2b40#64 8 = 2100000000000000#64 :=
    gl.limits.read 88 8 2100000000000000 (by decide)
  have money : Consensus.maxMoney = 2100000000000000 := by decide
  rw [money] at low bad good
  induction xs generalizing r i t with
  | nil =>
    go_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact good (by simpa using low) r (by rv_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have value := one.value
    have shown' := one.shown
    have own' := one.own
    have wide := x.value.toNat_lt
    rw [List.length_cons] at count
    rw [List.map_cons, List.sum_cons] at bad good
    go_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    go_run
    have sign : (BitVec.ofNat 64 x.value.toNat).toInt < 0 ↔ 2 ^ 63 ≤ x.value.toNat := by
      rw [BitVec.toInt_neg_iff, BitVec.toNat_ofNat]
      omega
    refine leads_branch (fun minus => bad (by rw [sign] at minus; omega) _ _ (by simp)
      (by rv_keeps)) fun plus => ?_
    rw [sign] at plus
    have int : (BitVec.ofNat 64 x.value.toNat).toInt = x.value.toNat := by
      rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega
    go_run
    rw [int]
    refine leads_branch (fun large => bad (by omega) _ _ (by simp) (by rv_keeps)) fun few => ?_
    go_run
    have int : (BitVec.ofNat 64 x.value.toNat + BitVec.ofNat 64 t).toInt =
        ((t + x.value.toNat : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_add] <;>
        simp only [BitVec.toNat_ofNat] <;> omega
    rw [int, ite_eq_right (by omega)]
    go_run
    rw [int]
    refine leads_branch (fun fits => ?_) fun large =>
      bad (by omega) _ _ (by simp) (by rv_keeps)
    go_run 350
    exact ih (i := i + 1) (t := t + x.value.toNat) (by omega) (by go_word) (by go_word) (by go_word)
      (by omega) (by simpa only [↓readPut, readKnown] using rest)
      (fun h q at_ mem kept => bad (by omega) q at_ mem (by rv_keeps))
      (fun h q kept => good (by omega) q (by rv_keeps))

end BtcLean.Impl.ISA.RV64.Chain
