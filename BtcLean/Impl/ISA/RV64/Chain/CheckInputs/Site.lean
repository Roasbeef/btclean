import BtcLean.Consensus.CoinbaseStateless
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinView
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.ValueOut

/-!
# A call of `CheckTxInputs`

The caller gives a transaction that is not a coinbase, the view of the coins, the height
of the block and a place for the fee.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m mid heap : Memory}

/-- A call of `CheckTxInputs`. It uses 66384 bytes of stack. -/
structure FeeSite (V : CoinView p H) (r : Nat → Word) (tx : Tx) (utxos : UtxoSet)
    (height : Nat) (F : List (Word × Nat)) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 66384#64, 66384)
  /-- The stack is in use. -/
  taken : H.Owned m (r 2 - 66384#64) 66384
  /-- The stack is apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 2 - 66384#64, 66384)
  /-- The transaction. -/
  object : TxAt p (r 10) tx m
  /-- The constants for the number of records. -/
  inverses : Inverses p m
  /-- The maximum amount. -/
  money : MoneyLimit p m
  /-- The view. -/
  view : V.holds (r 12) utxos F m
  /-- The height of the block. -/
  tall : r 13 = BitVec.ofNat 64 height
  /-- It has 31 bits. -/
  high : height < 2 ^ 31
  /-- The number of inputs has 31 bits. -/
  count : tx.body.inputs.val.length < 2 ^ 31
  /-- The transaction is not a coinbase. -/
  plain : ¬tx.Coinbase
  /-- The sum of its outputs is in range. -/
  outputs : tx.valueOut ≤ Consensus.maxMoney
  /-- There is room for the coins. -/
  room : ∃ k, V.room (r 12) m (k + 2 * (tx.body.inputs.val.length * V.cost))
  /-- The place for the fee. -/
  fee : Owned p.readable p.writable 8 (r 14, 8)
  /-- It is in use. -/
  feeTaken : H.Owned m (r 14) 8
  /-- It is apart from the view. -/
  feeOff : ∀ f ∈ F, Apart f (r 14, 8)
  /-- It is apart from the stack. -/
  feeGap : Apart (r 2 - 66384#64, 66384) (r 14, 8)

end BtcLean.Impl.ISA.RV64.Chain
