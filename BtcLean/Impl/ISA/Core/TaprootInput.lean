import BtcLean.Impl.ISA.Core.LoadedInput
import BtcLean.Impl.ISA.Core.SpentLimits
import BtcLean.Impl.ISA.Spend.LegacyRules
import BtcLean.Impl.ISA.Spend.SimpleScript
import BtcLean.Impl.ISA.Spend.TaprootRules

/-!
  # A Taproot input that fits in the caller's memory

  Checked claims:
  * The definition adds the locking script and the sizes of all spent outputs
    to the conditions on every loaded input.
-/

namespace BtcLean.Impl.ISA.Core.WitnessLoader

open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Spend (SimpleScript versionOneScript)

/-- Input `i` spends a P2TR output with the program `program`. The caller's
memory has room for all spent outputs. The unlocking script is a simple script
with `n` tokens. Only the empty one can succeed. -/
structure TaprootInput (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin)
    (program : List UInt8) (n : Nat) : Prop extends LoadedInput coins i tx input coin where
  /-- The locking script. -/
  lock : coin.output.scriptPubKey.code.val = versionOneScript program
  /-- The size of the program. -/
  size : program.length = 32
  /-- The spent outputs. -/
  outputs : SpentLimits (coins.map Coin.output)
  /-- The unlocking script. -/
  simple : SimpleScript n input.scriptSig.code.val

end BtcLean.Impl.ISA.Core.WitnessLoader
