import BtcLean.Consensus.CheckTransaction
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.X86.Chain.Go.Indexed
import BtcLean.Impl.ISA.X86.Chain.Go.Width
import BtcLean.Impl.ISA.X86.Chain.TxState

/-!
  # The output values in btcd's transaction check on x86-64

  CheckTransactionSanity adds the values of the outputs. It checks each value
  and each partial sum. The rule only bounds the whole sum, which is the same
  because the values are not negative there.

  Checked claims:
  * `leads_txValues`: the loop leaves early exactly when the sum is too large.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers OutputAt count_le)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r r₀ : Nat → Word} {m m₀ : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop over the outputs. The first `i` values have the sum `t`. When the
whole sum is too large, the function goes on at one of four errors. -/
theorem leads_txValues {post : State → Prop} {tx d : Word} {e cost : Nat}
    (ready : Ready G S r₀ m₀ [(r₀ 4 + 8#64, 8)] [] (G.deep + 592) cost)
    {n : Nat} (small : n < 2 ^ 63) (xs : List TxOut)
    (st : TxState G S r₀ m₀ cost tx e r m)
    {i t : Nat} (count : i + xs.length = n) (len : r 9 = BitVec.ofNat 64 n)
    (index : r 0 = BitVec.ofNat 64 i) (total : r 1 = BitVec.ofNat 64 t) (base : r 8 = d)
    (low : t ≤ Consensus.maxMoney)
    (rows : Pointers G.base S (OutputAt G.base S) (d + BitVec.ofNat 64 i <<< 3) xs)
    (bad : ¬t + (xs.map fun o => o.value.toNat).sum ≤ Consensus.maxMoney →
      ∀ q g at_, at_ = 0x7c1c68#64 ∨ at_ = 0x7c1bb1#64 ∨ at_ = 0x7c1b2f#64 ∨ at_ = 0x7c1a7d#64 →
        TxState G S r₀ m₀ cost tx e q m → Leads G.p G.lib ⟨at_, q, g, m, fs⟩ post)
    (good : t + (xs.map fun o => o.value.toNat).sum ≤ Consensus.maxMoney →
      ∀ q g, TxState G S r₀ m₀ cost tx e q m → Leads G.p G.lib ⟨0x7c1cf8#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c1a40#64, r, f, m, fs⟩ post := by
  have money : Consensus.maxMoney = 2100000000000000 := by decide
  rw [money] at low bad good
  induction xs generalizing r f i t with
  | nil =>
    obtain ⟨now, code, mid, own, arg⟩ := st
    xgo_resume 584
    xgo_run
    rw [ite_eq_left ((count_le (by omega) (by omega)).mpr (by simpa using count.ge))]
    exact good (by simpa using low) r _ ⟨now, code, mid, own, arg⟩
  | cons x xs ih =>
    obtain ⟨now, code, mid, own, arg⟩ := st
    obtain ⟨shown, inside, one, rest⟩ := rows_cons rows
    have value := one.value
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    have wide := x.value.toNat_lt
    rw [List.length_cons] at count
    rw [List.map_cons, List.sum_cons] at bad good
    xgo_resume 584
    xgo_run
    rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
    xgo_run
    have sign : (BitVec.ofNat 64 x.value.toNat).toInt < 0 ↔ 2 ^ 63 ≤ x.value.toNat := by
      rw [BitVec.toInt_neg_iff, BitVec.toNat_ofNat]
      omega
    refine leads_branch (fun minus => bad (by rw [sign] at minus; omega) _ _ _ (by simp)
      (by xtx_state)) fun plus => ?_
    rw [sign] at plus
    have int : (BitVec.ofNat 64 x.value.toNat).toInt = x.value.toNat := by
      rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega
    xgo_run
    rw [int]
    refine leads_branch (fun large => bad (by omega) _ _ _ (by simp) (by xtx_state)) fun few => ?_
    xgo_run
    have int : (BitVec.ofNat 64 x.value.toNat + BitVec.ofNat 64 t).toInt =
        ((t + x.value.toNat : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_add] <;>
        simp only [BitVec.toNat_ofNat] <;> omega
    rw [int, ite_eq_right (by omega)]
    xgo_run
    rw [int]
    refine leads_branch (fun fits => ?_) fun large => bad (by omega) _ _ _ (by simp) (by xtx_state)
    xgo_run 448
    exact ih (f := _) (i := i + 1) (t := t + x.value.toNat) (by xtx_state) (by omega) (by xtx_fact)
      (by xtx_fact) (by xgo_word) (by xtx_fact) (by omega) (rows_next rest)
      (fun h q g at_ mem st => bad (by omega) q g at_ mem st)
      (fun h q g st => good (by omega) q g st)

end BtcLean.Impl.ISA.X86.Chain
