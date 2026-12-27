import BtcLean.Impl.ISA.X86.Chain.Coins.UpdateCoins.Finish
import BtcLean.Impl.ISA.X86.Chain.Coins.UpdateCoins.Locals
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The states of the loop of `UpdateCoins` on x86-64

Checked claims: none, this module has the descriptions only.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HandingOver UndoAt UndoHead spendFirst undoRanges)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {H : Heap (UserData p)}

/-- The registers that stay the same in the loop. -/
structure UpdateRegs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 120#64
  /-- The vector for the undo data. -/
  u5 : u 5 = r 2
  /-- The direction flag is clear. -/
  df : Forward u

/-- The function has moved the coins of the first `i` inputs into the undo data. -/
def UpdateHeld (V : CoinView p H) (r : Nat → Word) (tx : Tx) (coins : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) (i : Nat) (heap : Memory) : Prop :=
  ∃ F' a cs, cs.length = i ∧ UndoHead (r 2) a tx.body.inputs.val.length i heap ∧
    UndoAt (user p) H a tx.body.inputs.val.length cs heap ∧
    (∀ j, ∀ lt : j < tx.body.inputs.val.length, ∀ small : j < cs.length,
      coins.lookup tx.body.inputs.val[j].prevout = some cs[j].1) ∧
    HandingOver V (updateRanges r) (r 6) (spendFirst coins tx i) F m
      (units (48 * tx.body.inputs.val.length) + i * V.cost) F'
      (undoRanges a tx.body.inputs.val.length cs) heap

/-- The loop is in front of the input `i`. The inputs start at `b`. -/
def UpdateLoop (V : CoinView p H) (fs b : Word) (r : Nat → Word) (tx : Tx) (coins : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) (i : Nat) : State → Prop :=
  Reached (coreAMD64UpdateCoinsBase + 256#64) fs fun u heap => UpdateRegs r u ∧
    u 3 = b + BitVec.ofNat 64 (104 * i) ∧ UpdateSaved p fs r m heap ∧
    UpdateLocals (b + BitVec.ofNat 64 (104 * tx.body.inputs.val.length)) r heap ∧
    UpdateHeld V r tx coins F m i heap

/-- The loop is over. -/
def UpdateDone (V : CoinView p H) (fs b : Word) (r : Nat → Word) (tx : Tx) (coins : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) : State → Prop :=
  Reached (coreAMD64UpdateCoinsBase + 600#64) fs fun u heap => UpdateRegs r u ∧
    UpdateSaved p fs r m heap ∧
    UpdateLocals (b + BitVec.ofNat 64 (104 * tx.body.inputs.val.length)) r heap ∧
    UpdateHeld V r tx coins F m tx.body.inputs.val.length heap

end BtcLean.Impl.ISA.X86.Chain
