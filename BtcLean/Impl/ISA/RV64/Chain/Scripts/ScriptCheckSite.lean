import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptSite
import BtcLean.Impl.ISA.RV64.Chain.Scripts.HashedData
import BtcLean.Impl.ISA.RV64.Chain.TempScript

/-!
# A call of `CScriptCheck::operator()`

`CheckInputScripts` builds one object of 80 bytes for each input. The object has the spent output,
the transaction, the index of the input, the flags and two pointers to caches.

Checked claims:

* `ScriptCheckSite` states what the call gets.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Script (Flags)
open CoreSpend (Data)

/-- A call with the object at A0 for input `i` of `tx`, which spends `coin`. -/
structure ScriptCheckSite (p : Permissions) (lib : Library) (H : Heap (Data p))
    (K : ScriptCaches p H) (flags : Flags) (cell : Word) (r : Nat → Word) (tx : Tx)
    (coins : List Coin) (i : Nat) (coin : Coin) (data b d : Word)
    (outs : List (List UInt8 × Word)) (m : Memory) : Prop where
  /-- The guard for the stack and the byte functions. -/
  host : Host p lib cell m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 786432#64, 786432)
  /-- It is in use. -/
  stackTaken : H.Owned m (r 2 - 786432#64) 786432
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (r 10, 80)
  /-- It is in use. -/
  objectTaken : H.Owned m (r 10) 80
  /-- The input of the coins. -/
  input : coins[i]? = some coin
  /-- There is one coin for each input. -/
  count : coins.length = tx.body.inputs.val.length
  /-- The transaction. -/
  transaction : TxAt p (readLE m (r 10 + 40#64) 8) tx m
  /-- Its sizes. -/
  fit : TxFit tx
  /-- The amount of the spent output. -/
  amount : readLE m (r 10) 8 = coin.output.value.toBitVec
  /-- A copy of the script of the spent output. -/
  script : TempScript p H (r 10 + 8#64) coin.output.scriptPubKey.code.val d m
  /-- The index of the input. -/
  index : readLE m (r 10 + 48#64) 4 = BitVec.ofNat 64 i
  /-- The flags. -/
  mask : readLE m (r 10 + 52#64) 4 = BitVec.setWidth 64 (BitVec.setWidth 32 (flagArgument flags))
  /-- The flag that says to store signatures in the cache. -/
  store : readLE m (r 10 + 56#64) 1 = 0#64 ∨ readLE m (r 10 + 56#64) 1 = 1#64
  /-- The signature cache. -/
  signatures : readLE m (r 10 + 72#64) 8 = K.place + 200#64
  /-- The error code before the check. -/
  error : readLE m (r 10 + 60#64) 4 = 1#64
  /-- The data object. -/
  stored : readLE m (r 10 + 64#64) 8 = data
  /-- The program may use the data object. -/
  usable : Owned p.readable p.writable 8 (data, 296)
  /-- It is ready. -/
  ready : HashedData p H data tx coins b outs m
  /-- The caches are in a valid state. -/
  caches : K.holds m
  /-- The entries are right for this transaction. -/
  covers : K.covers tx coins
  /-- The caches are apart from the stack of the call. -/
  apart : ∀ q ∈ K.ranges, Apart q (r 2 - 786432#64, 786432)

end BtcLean.Impl.ISA.RV64.Chain
