import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveInputs.Regs
import BtcLean.Impl.ISA.X86.Chain.Coins.HaveInputs.Start

/-!
# The loop of `HaveInputs` on x86-64

The registers and the memory in front of an input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FirstHeld Watching)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {H : Heap (UserData p)}

/-- The registers while the function works on the input `i`. -/
structure HaveRegs (i : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 56#64
  /-- The address of `HaveCoin`. -/
  u3 : u 3 = coreAMD64HaveCoinBase
  /-- The constant for the number of records. -/
  u5 : u 5 = 5675921253449092805#64
  /-- The index. -/
  u12 : u 12 = BitVec.ofNat 64 i
  /-- The transaction. -/
  u13 : u 13 = r 6
  /-- The view. -/
  u14 : u 14 = r 7
  /-- A register that the function never touches. -/
  u15 : u 15 = r 15
  /-- The direction flag. -/
  df : Forward u

/-- The loop is in front of the input `i`. -/
def HaveLoop (V : CoinView p H) (fs : Word) (r : Nat → Word) (b : Word) (tx : Tx)
    (utxos : UtxoSet) (F : List (Word × Nat)) (m : Memory) (i : Nat) : State → Prop :=
  Reached (coreAMD64HaveInputsBase + 139#64) fs fun u heap => HaveRegs i r u ∧ u 1 = b ∧
    u 2 = BitVec.ofNat 64 i ∧ FirstHeld utxos tx i ∧ HaveSaved p fs r m heap ∧
      ∃ F', Watching V (r 4 - 65576#64, 65576) (r 7) utxos F m (i * V.cost) F' heap

end BtcLean.Impl.ISA.X86.Chain
