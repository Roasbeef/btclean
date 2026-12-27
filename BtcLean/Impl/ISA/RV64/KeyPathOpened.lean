import BtcLean.Impl.ISA.RV64.KeyPathRun
import BtcLean.Impl.ISA.RV64.TapOpened

/-!
  # The state in which Execute gets a Taproot key spend on RV64

  Checked claims:
  * The record names every premise of the run: the engine that NewEngine made
    for a locking script OP_1 and a key of 32 bytes, the code and the services,
    the transaction, and the witness of one signature and at most one annex.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Tools)
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools KeySpend spend)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

/-- The engine is ready for a Taproot key spend. The locking script is at
`data`, and the headers of the witness are at `wit`. -/
structure KeyOpened (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (m : Memory)
    (old g vm pair main data cap wit : Word) (depth below e fee most : Nat)
    (ctx : SpendContext) (witness : List (List UInt8)) (key sig : List UInt8) : Prop extends
    TapOpened p lib H I m old g vm pair main data cap wit depth witness.length key where
  /-- The area covers the deepest call. -/
  deep : 8 ≤ e ∧ e + 1072 ≤ depth
  /-- verifyTaprootKeySpend. -/
  spends : Linked p I m (spend, btcdRV64VerifyTaprootKeySpend)
  /-- The code and the services of the signature check. -/
  build : BuildTools p lib H below I m e fee most
  /-- The witness has a signature and at most one annex. -/
  shape : witness.length = 1 ∨ witness.length = 2 ∧ ∃ a, annex? witness = some a
  /-- The arguments of the key spend, among them the transaction. -/
  args : KeySpend p lib H e fee (Head I vm) m (passed m vm wit) ctx witness key sig most
  /-- The witness belongs to the checked input. -/
  table : readLE m (TxRead.entry m (vm + 8 + 8) ctx.index + 64) 8 = wit

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
