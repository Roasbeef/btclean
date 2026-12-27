import BtcLean.Impl.ISA.RV64.Chain.Coins.InputSum
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.HashRegs
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.HashStart

/-!
# The loop of `GetP2SHSigOpCount` on x86-64

The registers and the memory in front of an input. The numbers that the loop adds
up are those of the RV64 proof. The count is in the frame of the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (hashRoom hashTerm sumFirst)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {H : Heap (UserData p)}

/-- The registers while the function works on the input `i`. -/
structure HashRegs (i : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 88#64
  /-- The transaction. -/
  u13 : u 13 = r 7
  /-- The view. -/
  u14 : u 14 = r 6
  /-- The constant for the number of records. -/
  u15 : u 15 = 5675921253449092805#64
  /-- The index. -/
  u12 : u 12 = BitVec.ofNat 64 i
  /-- The direction flag. -/
  df : Forward u

/-- The loop is in front of the input `i`. -/
def HashLoop (V : CoinView p H) (fs : Word) (r : Nat → Word) (b : Word) (tx : Tx)
    (utxos : UtxoSet) (coins : List Coin) (F : List (Word × Nat)) (m : Memory) (i : Nat) :
    State → Prop :=
  Reached (coreAMD64GetP2SHSigOpCountBase + 132#64) fs fun u heap =>
    HashRegs i r u ∧ u 2 = b ∧ u 1 = BitVec.ofNat 64 i ∧
      readLE heap (r 4 - 76#64) 4 = zx (word (sumFirst hashTerm coins tx i)) ∧
        ∃ F', Viewing V fs r 65640 (r 6) utxos F m (sumFirst (hashRoom V) coins tx i) F' heap

end BtcLean.Impl.ISA.X86.Chain
