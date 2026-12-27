import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Saved
import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.Watching
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# The loop of `AddCoins`

In front of the output `i` the view stands for the set with the coins of the first `i`
outputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The coinbase flag as a word. -/
def baseFlag (tx : Tx) : Word := if tx.Coinbase then 1#64 else 0#64

/-- The registers in front of the output `i`. -/
structure PutRegs (tx : Tx) (i : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 304#64
  /-- The index. -/
  u8 : u 8 = BitVec.ofNat 64 i
  /-- The transaction. -/
  u9 : u 9 = r 11
  /-- The offset of the output. -/
  u18 : u 18 = BitVec.ofNat 64 (40 * i)
  /-- The view. -/
  u20 : u 20 = r 10
  /-- The outpoint in the frame. -/
  u21 : u 21 = r 2 - 208#64
  /-- The function does not check for older coins. -/
  u23 : u 23 = 0#64
  /-- The coinbase flag. -/
  u24 : u 24 = baseFlag tx
  /-- The coin in the frame. -/
  u25 : u 25 = r 2 - 168#64
  /-- The coinbase flag again. -/
  u26 : u 26 = baseFlag tx
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

variable {p : Permissions} {H : Heap (Data p)}

/-- The loop is in front of the output `i`. -/
def PutLoop (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word) (tx : Tx)
    (coins : UtxoSet) (height : Nat) (F : List (Word × Nat)) (m : Memory) (i : Nat) :
    State → Prop :=
  Reached (coreRV64AddCoinsBase + 102#64) fun u heap => PutRegs tx i r u ∧
    PutSaved p lib cell r heap ∧ PutWords r height heap ∧
    ∃ F', Watching V (r 2 - 16688#64, 16688) (r 10) (putFirst coins tx height i) F m
      (putRoom V i) F' heap

end BtcLean.Impl.ISA.RV64.Chain
