import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Fault
import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Regs

/-!
# The rejections of `CheckTxInputs` on x86-64

The function has four places that reject a transaction. The compiled code has a fifth
one for a fee out of range, but no transaction gets there.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FeeFault)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {H : Heap (UserData p)}

/-- The offset of the code that builds the reason. -/
def faultOffset : FeeFault → Word
  | .missing => 624#64
  | .immature => 1808#64
  | .range => 251#64
  | .below => 2920#64

/-- The place of the state that records the rejection. The loop keeps it in the
frame. -/
def FaultState (r u : Nat → Word) (heap : Memory) : FeeFault → Prop
  | .missing | .below => u 3 = r 6
  | .immature | .range => readLE heap (r 4 - 760#64) 8 = r 6

/-- The function is in front of the code for this rejection. -/
def FeeRefused (V : CoinView p H) (fs : Word) (r : Nat → Word) (tx : Tx) (utxos : UtxoSet)
    (height : Nat) (F : List (Word × Nat)) (m : Memory) (fault : FeeFault) (t : State) : Prop :=
  FeeAt V fs r utxos F m (faultOffset fault) (2 * (tx.body.inputs.val.length * V.cost))
    (fun u _ heap => FaultState r u heap fault) t ∧ fault.Fails tx utxos height

end BtcLean.Impl.ISA.X86.Chain
