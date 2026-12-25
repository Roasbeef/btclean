import BtcLean.Impl.ISA.X86.ScriptHashLoaded
import BtcLean.Impl.ISA.X86.WitnessAgree
import BtcLean.Impl.ISA.X86.WitnessLoadedCall

/-!
  # The record `LoadedInput`

  Input `i` of a transaction with sizes for which the caller's memory has
  room.

  Checked claims:
  * The input exists.
  * The amount of the coin is the amount of the spend.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (KeyScript SimpleScript inputSpend versionZeroScript)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token payToPubKeyHashScript)
open BtcLean.Secp256k1 (Point)
open Verify.SequencePool (permissions)

variable {flags : Script.Flags} {f : Flags} {coins : List Coin} {i n k : Nat} {tx : Tx}
  {input : TxIn} {coin : Coin} {key : Token} {signature pubkey script inner : List UInt8}
  {program : List UInt8} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {lib : Library}

/-- Input `i` of a transaction with sizes for which the caller's memory has
room. -/
structure LoadedInput (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin) :
    Prop where
  /-- The transaction is not larger than a block. -/
  limits : Spend.TxLimits tx.body
  /-- There is one coin for each input. -/
  ordered : coins.length = tx.body.inputs.val.length
  /-- The input. -/
  selected : tx.body.inputs.val[i]? = some input
  /-- Its coin. -/
  spent : coins[i]? = some coin
  /-- The amount is not negative as a signed word. -/
  amount : coin.output.value.toBitVec.toNat < 2 ^ 63
  /-- The size of the locking script. -/
  small : coin.output.scriptPubKey.code.val.length ≤ 10000
  /-- The unlocking script fits in its page. -/
  short : input.scriptSig.code.val.length ≤ 3840
  /-- The size of the witness. -/
  witness : WitnessLimits (tx.inputWitness i)

/-- The input exists. -/
theorem LoadedInput.valid (h : LoadedInput coins i tx input coin) :
    i < tx.body.inputs.val.length :=
  (List.getElem?_eq_some_iff.mp h.selected).choose

/-- The amount of the coin is the amount of the spend. -/
theorem LoadedInput.paid (h : LoadedInput coins i tx input coin) :
    (inputSpend coins i tx).amount = coin.output.value := by
  simp [Script.SpendContext.amount, h.spent]

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
