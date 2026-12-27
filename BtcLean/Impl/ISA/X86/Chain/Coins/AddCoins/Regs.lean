import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Regs
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Saved
import BtcLean.Impl.ISA.X86.Chain.Coins.AddCoins.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The loop of `AddCoins` on x86-64

In front of the output `i` the view stands for the set with the coins of the first `i`
outputs.

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Watching baseFlag putFirst putRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The registers in front of the output `i`. -/
structure PutRegs (tx : Tx) (height i : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 248#64
  /-- The transaction. -/
  u3 : u 3 = r 6
  /-- The index. -/
  u5 : u 5 = BitVec.ofNat 64 i
  /-- The view. -/
  u12 : u 12 = r 7
  /-- The coinbase flag. -/
  u13 : u 13 = baseFlag tx
  /-- The height. -/
  u14 : u 14 = BitVec.ofNat 64 height
  /-- The function does not check for older coins. -/
  u15 : (u 15).setWidth 8 = 0#8
  /-- The direction flag is clear. -/
  df : Forward u

variable {p : Permissions} {H : Heap (UserData p)}

/-- The loop is in front of the output `i`. -/
def PutLoop (V : CoinView p H) (fs : Word) (r : Nat → Word) (tx : Tx) (coins : UtxoSet)
    (height : Nat) (F : List (Word × Nat)) (m : Memory) (i : Nat) : State → Prop :=
  Reached (coreAMD64AddCoinsBase + 104#64) fs fun u heap => PutRegs tx height i r u ∧
    PutSaved p fs r m heap ∧
    ∃ F', Watching V (r 4 - 4760#64, 4760) (r 7) (putFirst coins tx height i) F m
      (putRoom V i) F' heap

end BtcLean.Impl.ISA.X86.Chain
