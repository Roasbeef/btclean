import BtcLean.Consensus.BlockSpentCoins
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.X86.Chain.Coins.CallSite

/-!
# The arguments of the functions that count signature operations of a transaction on x86-64

Both functions get the transaction at RDI and the coin view at RSI. They need a coin
for every input, unless the transaction is a coinbase.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (TxAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call with `N` bytes of stack. -/
structure CostSite {p : Permissions} {H : Heap (UserData p)} (V : CoinView p H) (r : Nat → Word)
    (N : Nat) (tx : Tx) (utxos : UtxoSet) (coins : List Coin) (F : List (Word × Nat))
    (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - BitVec.ofNat 64 N, N)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  taken : H.Owned m (r 4 - BitVec.ofNat 64 N) (N + 8)
  /-- They are apart from the view. -/
  off : ∀ f ∈ F, Apart f (r 4 - BitVec.ofNat 64 N, N + 8)
  /-- The transaction. -/
  object : TxAt (user p) (r 7) tx m
  /-- The view. -/
  view : V.holds (r 6) utxos F m
  /-- The coins of the inputs. -/
  found : tx.inputCoins? utxos = some coins
  /-- The number of inputs has 31 bits. -/
  count : tx.body.inputs.val.length < 2 ^ 31
  /-- The scripts of the inputs are not too long. -/
  small : ∀ input ∈ tx.body.inputs.val, input.scriptSig.code.val.length ≤ largeLimit

end BtcLean.Impl.ISA.X86.Chain
