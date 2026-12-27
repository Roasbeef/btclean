import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Finish

/-!
# The registers of `UpdateCoins`
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The registers that hold the arguments. The inputs end at `e`. -/
structure UpdateRegs (e : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The view. -/
  u8 : u 8 = r 11
  /-- The end of the inputs. -/
  u9 : u 9 = e
  /-- The transaction. -/
  u20 : u 20 = r 10
  /-- The vector for the undo data. -/
  u27 : u 27 = r 12
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

variable {p : Permissions} {H : Heap (Data p)}

/-- The transaction is not a coinbase. The function has not changed the undo data. -/
def UpdateReady (V : CoinView p H) (lib : Library) (cell b : Word) (r : Nat → Word) (tx : Tx)
    (coins : UtxoSet) (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Reached (coreRV64UpdateCoinsBase + 88#64) fun u heap =>
    UpdateRegs (b + BitVec.ofNat 64 (104 * tx.body.inputs.val.length)) r u ∧ u 17 = b ∧
      u 14 = BitVec.ofNat 64 tx.body.inputs.val.length ∧ UpdateSaved p lib cell r heap ∧
      Copy m heap (r 12) (r 12) 24 ∧ HandingOver V (updateRanges r) (r 11) coins F m 0 F [] heap

/-- The function has moved the coins of the first `i` inputs into the undo data. -/
def UpdateHeld (V : CoinView p H) (r : Nat → Word) (tx : Tx) (coins : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) (i : Nat) (heap : Memory) : Prop :=
  ∃ F' a cs, cs.length = i ∧ UndoHead (r 12) a tx.body.inputs.val.length i heap ∧
    UndoAt p H a tx.body.inputs.val.length cs heap ∧
    (∀ j, ∀ lt : j < tx.body.inputs.val.length, ∀ small : j < cs.length,
      coins.lookup tx.body.inputs.val[j].prevout = some cs[j].1) ∧
    HandingOver V (updateRanges r) (r 11) (spendFirst coins tx i) F m
      (units (48 * tx.body.inputs.val.length) + i * V.cost) F'
      (undoRanges a tx.body.inputs.val.length cs) heap

/-- The loop is in front of the input `i`. -/
def UpdateLoop (V : CoinView p H) (lib : Library) (cell b : Word) (r : Nat → Word) (tx : Tx)
    (coins : UtxoSet) (F : List (Word × Nat)) (m : Memory) (i : Nat) : State → Prop :=
  Reached (coreRV64UpdateCoinsBase + 200#64) fun u heap =>
    UpdateRegs (b + BitVec.ofNat 64 (104 * tx.body.inputs.val.length)) r u ∧
      u 18 = 18446744073709551615#64 ∧ u 21 = b + BitVec.ofNat 64 (104 * i) ∧
      UpdateSaved p lib cell r heap ∧ UpdateHeld V r tx coins F m i heap

/-- The loop is over. -/
def UpdateDone (V : CoinView p H) (lib : Library) (cell b : Word) (r : Nat → Word) (tx : Tx)
    (coins : UtxoSet) (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Reached (coreRV64UpdateCoinsBase + 530#64) fun u heap =>
    UpdateRegs (b + BitVec.ofNat 64 (104 * tx.body.inputs.val.length)) r u ∧
      UpdateSaved p lib cell r heap ∧
      UpdateHeld V r tx coins F m tx.body.inputs.val.length heap

end BtcLean.Impl.ISA.RV64.Chain
