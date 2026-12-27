import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Saved
import BtcLean.Impl.ISA.RV64.Chain.Coins.Watching
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# The state inside `CheckTxInputs`

Between two calls the function knows its arguments, its frame and the view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m mid heap : Memory}

/-- The registers that hold the arguments. -/
structure FeeRegs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 784#64
  /-- The state that records a rejection. -/
  u8 : u 8 = r 11
  /-- The view. -/
  u19 : u 19 = r 12
  /-- The height of the block. -/
  u23 : u 23 = r 13
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

/-- The function is at the offset `o`. -/
def FeeAt (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word) (utxos : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) (o : Word) (cost : Nat)
    (hold : (Nat → Word) → List (Word × Nat) → Memory → Prop) : State → Prop :=
  Reached (coreRV64CheckTxInputsBase + o) fun u heap => FeeRegs r u ∧ FeeSaved p lib cell r heap ∧
    ∃ F', hold u F' heap ∧
      Watching V (r 2 - 66384#64, 66384) (r 12) utxos F m cost F' heap

/-- The first word of the frame holds the result of `HaveInputs`. -/
def Flagged (r : Nat → Word) (v : Word) (heap : Memory) : Prop :=
  readLE heap (r 2 - 776#64) 8 = v

end BtcLean.Impl.ISA.RV64.Chain
