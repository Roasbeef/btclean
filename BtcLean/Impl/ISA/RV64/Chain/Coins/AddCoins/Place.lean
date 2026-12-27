import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Regs
import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.TempPlace

/-!
# The parts of a coin in the frame of `AddCoins`
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions}

/-- The function has a place `d` for the script of the output `x`, which has the number
`i`. The round started in the memory `m`. -/
structure PutPlace (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (tx : Tx) (height i : Nat) (x : TxOut) (m : Memory) (d : Word)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers. -/
  regs : PutRegs tx i r u
  /-- The answer whether an older coin may exist. -/
  u22 : u 22 = baseFlag tx
  /-- The frame. -/
  saved : PutSaved p lib cell r heap
  /-- Its two words. -/
  words : PutWords r height heap
  /-- What has changed in this round. -/
  since : Since H [] [(r 2 - 16688#64, 16688)] (units scriptLimit) m heap
  /-- Only writable bytes have changed. -/
  same : Frozen p m heap
  /-- The outpoint. -/
  point : OutPointAt p (r 2 - 208#64) (madePoint tx i) heap
  /-- The amount. -/
  value : readLE heap (r 2 - 168#64) 8 = x.value.toBitVec
  /-- The size field of the script. -/
  size : readLE heap (r 2 - 132#64) 4 =
    BitVec.ofNat 64 (if x.scriptPubKey.code.val.length ≤ 28 then x.scriptPubKey.code.val.length
      else x.scriptPubKey.code.val.length + 29)
  /-- The place. -/
  place : TempPlace p H (r 2 - 16688#64, 16688) m (r 2 - 160#64)
    x.scriptPubKey.code.val.length d heap

end BtcLean.Impl.ISA.RV64.Chain
