import BtcLean.Consensus.BlockReward
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.X86.Chain.Coins.CallSite

/-!
# A call of `CheckTxInputs` on x86-64

The caller gives a transaction, a state that records a rejection, a view, the height
of the block and a place for the fee.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (TxAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {H : Heap (UserData p)}

/-- A call of `CheckTxInputs`. It uses 66344 bytes of stack. -/
structure FeeSite (V : CoinView p H) (r : Nat → Word) (tx : Tx) (utxos : UtxoSet)
    (height : Nat) (F : List (Word × Nat)) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 66344#64, 66344)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  taken : H.Owned m (r 4 - 66344#64) 66352
  /-- They are apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 4 - 66344#64, 66352)
  /-- The transaction. -/
  object : TxAt (user p) (r 7) tx m
  /-- The view. -/
  view : V.holds (r 2) utxos F m
  /-- The height of the block. -/
  tall : (r 1).setWidth 32 = BitVec.ofNat 32 height
  /-- It has 31 bits. -/
  high : height < 2 ^ 31
  /-- The number of inputs has 31 bits. -/
  count : tx.body.inputs.val.length < 2 ^ 31
  /-- The transaction is not a coinbase. -/
  plain : ¬tx.Coinbase
  /-- The sum of its outputs is in range. -/
  outputs : tx.valueOut ≤ Consensus.maxMoney
  /-- There is room for the coins. -/
  room : ∃ k, V.room (r 2) m (k + 2 * (tx.body.inputs.val.length * V.cost))
  /-- The place for the fee. -/
  fee : Owned (reads p) (writes p) 8 (r 8, 8)
  /-- It is in use. -/
  feeTaken : H.Owned m (r 8) 8
  /-- It is apart from the view. -/
  feeOff : ∀ f ∈ F, Apart f (r 8, 8)
  /-- It is apart from the stack. -/
  feeGap : Apart (r 4 - 66344#64, 66352) (r 8, 8)

end BtcLean.Impl.ISA.X86.Chain
