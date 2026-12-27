import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Saved
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The parts of `CheckTxInputs` on x86-64

The registers and the memory between the parts of the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Watching)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {H : Heap (UserData p)}

/-- The registers that every part uses. -/
structure FeeRegs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 760#64
  /-- The view. -/
  u12 : u 12 = r 2
  /-- The direction flag. -/
  df : Forward u

/-- The function is at the offset `o`. -/
def FeeAt (V : CoinView p H) (fs : Word) (r : Nat → Word) (utxos : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) (o : Word) (cost : Nat)
    (hold : (Nat → Word) → List (Word × Nat) → Memory → Prop) : State → Prop :=
  Reached (coreAMD64CheckTxInputsBase + o) fs fun u heap => FeeRegs r u ∧
    FeeSaved p fs r m heap ∧ ∃ F', hold u F' heap ∧
      Watching V (r 4 - 66344#64, 66344) (r 2) utxos F m cost F' heap

end BtcLean.Impl.ISA.X86.Chain
