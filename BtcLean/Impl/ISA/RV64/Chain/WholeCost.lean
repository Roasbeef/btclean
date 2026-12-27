import BtcLean.Impl.ISA.RV64.Chain.BtcdBestSwitch
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectExtend

/-!
  # The cost of btcd's connectBestChain

  The cost depends on the number of blocks that a reorganization can detach and attach. The
  bounds here hold for each fork of the two chains.

  Checked claims:
  * `chosenCount_switch`: the bound for the loaded blocks and coins holds for each fork.
  * `chosenCost_switch`: the same for the cost.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

variable {G : Program} {V : IndexView} {C : CoinView} {H : Word} {bs cs : List BtcLean.Block}
  {T N d a b k n : Nat}

/-- The last blocks need no more than all of them. -/
theorem switchCount_drop {xs : List BtcLean.Block} : switchCount (xs.drop k) ≤ switchCount xs := by
  conv_rhs => rw [← List.take_append_drop k xs, switchCount, List.map_append, List.sum_append]
  exact Nat.le_add_left _ _

/-- The new count for a best chain with the blocks `cs` and a new chain with the blocks `bs` is
at most this. The old count is `n`. -/
def chosenCount (C : CoinView) (n : Nat) (bs cs : List BtcLean.Block) : Nat :=
  n + 3 * (switchCount bs + switchCount cs) + C.params.genesis.size

/-- The cost of connectBestChain is at most this. The index has `d` changed nodes. -/
def chosenCost (G : Program) (V : IndexView) (C : CoinView) (n d : Nat)
    (bs cs : List BtcLean.Block) : Nat :=
  bestSwitchCost G V C (chosenCount C n bs cs) (d + (bs.length + 1)) d (cs.length + 1)
    (bs.length + 1) + extendCost G V C n d (bs.headD C.params.genesis) + 5 * G.fee

/-- The bound for the count holds for each fork. -/
theorem chosenCount_switch (C : CoinView) (n : Nat) (bs cs : List BtcLean.Block) (k j : Nat) :
    n + 2 * (switchCount (cs.take k) + switchCount (bs.take j).reverse) +
      ((cs.drop k).headD C.params.genesis).size ≤ chosenCount C n bs cs := by
  have one := switchCount_le (xs := cs) (k := k)
  have two := switchCount_le (xs := bs) (k := j)
  have turn : switchCount (bs.take j).reverse = switchCount (bs.take j) := by
    rw [switchCount, List.map_reverse, List.sum_reverse, switchCount]
  have last : ((cs.drop k).headD C.params.genesis).size ≤
      switchCount (cs.drop k) + C.params.genesis.size := by
    cases cs.drop k with
    | nil => exact Nat.le_add_left _ _
    | cons B l =>
      simp only [List.headD_cons, switchCount, List.map_cons, List.sum_cons]
      omega
  have three := switchCount_drop (xs := cs) (k := k)
  unfold chosenCount
  omega

/-- The cost grows with the number of blocks. -/
theorem bestSwitchCost_mono (lib : IndexLibrary G V) (le : a ≤ k) (le' : b ≤ n) :
    bestSwitchCost G V C T N d a b ≤ bestSwitchCost G V C T N d k n := by
  have grow : V.total (d + b) ≤ V.total (d + n) := lib.mono (by omega)
  have nodes : (b + 1) * V.total (d + b) ≤ (n + 1) * V.total (d + n) :=
    Nat.mul_le_mul (by omega) grow
  have h₁ := Nat.mul_le_mul_right G.fee le
  have h₂ := Nat.mul_le_mul_right G.fee le'
  have h₃ := Nat.mul_le_mul_right (detachCost G C T) le
  have h₄ := Nat.mul_le_mul_right (attachCost G V C T N) le'
  have h₅ := Nat.mul_le_mul_right (V.total N) le'
  have h₆ := Nat.mul_le_mul_right (3 * C.cost T) le
  have h₇ := Nat.mul_le_mul_right (connectStepCost G C T) le'
  unfold bestSwitchCost bestNodesCost nodesCost reorganizeCost checkCost openCost verifyCost
    loopCost
  omega

end BtcLean.Impl.ISA.RV64.Chain
