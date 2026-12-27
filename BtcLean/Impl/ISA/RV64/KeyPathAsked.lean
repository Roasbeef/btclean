import BtcLean.Impl.ISA.RV64.KeyPathRun

/-!
  # The premises of verifyWitnessProgram for a Taproot key path spend on RV64

  This module only states the premises. The code, the services, the engine and the
  transaction are inputs.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools KeySpend spend spendCost spendRun)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

/-- The engine at `vm` and the witness at `wit` for a call of verifyWitnessProgram with a
Taproot program. The key is `key`. The witness has the signature `sig` and maybe an annex.
The stack below the caller has `depth` bytes. -/
structure KeyAsked (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (m : Memory)
    (vm wit : Word) (depth below e fee most : Nat) (ctx : SpendContext)
    (witness : List (List UInt8)) (key sig : List UInt8) : Prop where
  /-- The area covers the deepest call. -/
  deep : 8 ≤ e ∧ e + 1072 ≤ depth
  /-- verifyWitnessProgram. -/
  program : Linked p I m (verify, btcdRV64VerifyWitnessProgram)
  /-- verifyTaprootKeySpend. -/
  spends : Linked p I m (spend, btcdRV64VerifyTaprootKeySpend)
  /-- The code and the services for the Taproot data and the signature. -/
  build : BuildTools p lib H below I m e fee most
  /-- The engine is aligned. -/
  aligned : vm.toNat % 8 = 0
  /-- The Taproot rules are active. -/
  active : readLE m vm 4 &&& 65536 ≠ 0
  /-- The input is not marked as P2SH. -/
  unmarked : readLE m (vm + 82) 1 = 0
  /-- The engine has the witness program. -/
  found : readLE m (vm + 392) 8 ≠ 0 ∧ readLE m (vm + 400) 8 = 32
  /-- Its version is one. -/
  version : readLE m (vm + 384) 8 = 1
  /-- The headers of the witness items can be read. -/
  rows : Span (fun x => p.readable x ∧ I x) wit (24 * witness.length)
  /-- They are aligned. -/
  rowsAligned : wit.toNat % 8 = 0
  /-- The witness has a signature and maybe an annex. -/
  shape : witness.length = 1 ∨ witness.length = 2 ∧ ∃ a, annex? witness = some a
  /-- The signature, the key and the transaction. -/
  args : KeySpend p lib H e fee I m (passed m vm wit) ctx witness key sig most
  /-- The transaction input has this witness. -/
  table : readLE m (TxRead.entry m (vm + 8 + 8) ctx.index + 64) 8 = wit

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
