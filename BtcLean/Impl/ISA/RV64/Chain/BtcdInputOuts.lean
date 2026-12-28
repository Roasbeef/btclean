import BtcLean.Impl.ISA.RV64.Chain.ConnectCode
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf

/-!
  # The loop over the outputs in btcd's CheckTransactionInputs on RV64

  Checked claims:
  * `leads_inputOuts`: the loop adds the values of the outputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The first `i` outputs have the sum `t`. -/
theorem leads_inputOuts {post : State → Prop} (connect : Linked G.p BtcdConnectRV64.image m)
    (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63) (xs : List TxOut) {i t : Nat}
    (count : i + xs.length = n) (len : r 5 = BitVec.ofNat 64 n) (index : r 9 = BitVec.ofNat 64 i)
    (total : r 8 = BitVec.ofNat 64 t) (rows : Pointers G S (OutputAt G S) (r 6) xs)
    (next : ∀ q, q 8 = BitVec.ofNat 64 (t + (xs.map fun o => o.value.toNat).sum) →
      Keeps [1, 2, 7, 10, 27] q r → Leads G.p G.lib ⟨0x2fbeae#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2fbeaa#64, r, m⟩ post := by
  induction xs generalizing r i t with
  | nil =>
    obtain rfl : i = n := by simpa using count
    go_run
    rw [ite_eq_right (by omega)]
    exact next _ (by simpa using total) (by rv_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    have value := one.value
    have shown' := one.shown
    have own' := one.own
    rw [List.length_cons] at count
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc] at next
    go_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run 0x472
    exact ih (i := i + 1) (t := t + x.value.toNat) (by omega) (by go_word) (by go_word)
      (by go_word) (by simpa only [↓readPut, readKnown] using rest)
      fun q sum kept => next q sum (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
