import BtcLean.Impl.ISA.Core.LoadedInput
import BtcLean.Impl.ISA.Spend.SimpleScript
import BtcLean.Impl.ISA.Spend.WitnessRules

/-!
  # An input that spends a witness program

  Checked claims:
  * The definition states the form of the locking script and of the unlocking
    script.
-/

namespace BtcLean.Impl.ISA.Core.WitnessLoader

open BtcLean.Impl.ISA.Spend (SimpleScript versionZeroScript)

/-- Input `i` of a transaction spends an output with the version 0 program
`program`. The unlocking script has at most `n` tokens, all simple. -/
structure WitnessOutput (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin)
    (program : List UInt8) (n : Nat) : Prop extends LoadedInput coins i tx input coin where
  /-- The locking script. -/
  lock : coin.output.scriptPubKey.code.val = versionZeroScript program
  /-- The unlocking script has only simple tokens. -/
  simple : SimpleScript n input.scriptSig.code.val

end BtcLean.Impl.ISA.Core.WitnessLoader
