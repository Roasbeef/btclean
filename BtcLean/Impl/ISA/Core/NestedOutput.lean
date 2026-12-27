import BtcLean.Impl.ISA.Core.LoadedInput
import BtcLean.Impl.ISA.Spend.AnswerVerdict
import BtcLean.Impl.ISA.Spend.DataPushes
import BtcLean.Impl.ISA.Spend.WitnessRules

/-!
  # An input that spends a witness program inside P2SH

  Checked claims:
  * The definition states the form of the locking script, of the unlocking
    script and of the redeem script.
-/

namespace BtcLean.Impl.ISA.Core.WitnessLoader

open BtcLean.Impl.ISA.Spend (DataPushes payToScriptHashScript versionZeroScript)
open BtcLean.Script (Token)

/-- Input `i` of a transaction spends a script hash. Its last push is a
redeem script with the version 0 program `program`. -/
structure NestedOutput (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin)
    (tokens : List Token) (redeem : Token) (hash program : List UInt8) : Prop
    extends LoadedInput coins i tx input coin where
  /-- The unlocking script pushes the redeem script last. -/
  unlock : DataPushes input.scriptSig.code.val (tokens ++ [redeem])
  /-- It is not longer than the rules allow. -/
  brief : input.scriptSig.code.val.length ≤ 10000
  /-- There are at most 30 pushes before it. -/
  few : tokens.length ≤ 30
  /-- The locking script. -/
  lock : coin.output.scriptPubKey.code.val = payToScriptHashScript hash
  /-- The hash has 20 bytes. -/
  width : hash.length = 20
  /-- The redeem script. -/
  nested : redeem.data = versionZeroScript program

end BtcLean.Impl.ISA.Core.WitnessLoader
