import BtcLean.Impl.ISA.X86.Chain.ConnectCode
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled

/-!
  # The loop over the outputs in btcd's CheckTransactionInputs on x86-64

  Checked claims:
  * `leads_inputOuts`: the loop adds the values of the outputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given OutputAt Pointers)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {d : Word} {m : Memory} {fs : Word} {xs : List TxOut}

set_option maxRecDepth 65536 in
/-- The loop goes on with the output `i`. The outputs before have the sum `t`. -/
theorem leads_inputOuts {post : State → Prop} (connect : Linked G.p BtcdConnectAMD64.image m)
    (still : Still S.I S.start m) (rows : Pointers G.base S (OutputAt G.base S) d xs)
    (small : xs.length < 2 ^ 63) (k : Nat) : ∀ (i t : Nat) (r : Nat → Word) (g : Flags),
    i + k = xs.length → r 2 = BitVec.ofNat 64 xs.length → r 1 = BitVec.ofNat 64 i →
    r 3 = BitVec.ofNat 64 t → r 6 = d →
    (∀ q g, q 3 = BitVec.ofNat 64 (t + ((xs.drop i).map fun o => o.value.toNat).sum) →
      Keeps [0, 4, 5, 9, 14, 46, 47, 48] q r → Leads G.p G.lib ⟨0x7cc57e#64, q, g, m, fs⟩ post) →
    Leads G.p G.lib ⟨0x7cc579#64, r, g, m, fs⟩ post := by
  induction k with
  | zero =>
    intro i t r g count len index total list next
    obtain rfl : i = xs.length := by omega
    xgo_run
    rw [ite_eq_right (by omega)]
    exact next _ _ (by simpa using total) (by x_keeps)
  | succ k ih =>
    intro i t r g count len index total list next
    have lt : i < xs.length := by omega
    obtain ⟨shown, own, one⟩ := rows.at_ lt
    have value := one.value
    have shown' : Shown (reads G.p) 8 _ := one.shown
    have own' := one.own
    replace shown : Shown (reads G.p) 8 _ := shown
    rw [List.drop_eq_getElem_cons lt, List.map_cons, List.sum_cons, ← Nat.add_assoc] at next
    xgo_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run 1552
    simp only [index_eight]
    xgo_run 1561
    refine ih (i + 1) (t + xs[i].value.toNat) _ _ (by omega) ?_ ?_ ?_ ?_
      fun q g sum kept => next q g sum (by x_keeps)
    all_goals simp only [↓readPut]
    all_goals first | assumption | rw [BitVec.ofNat_add]

end BtcLean.Impl.ISA.X86.Chain
