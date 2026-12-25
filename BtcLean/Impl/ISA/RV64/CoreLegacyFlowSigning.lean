import BtcLean.Impl.ISA.Core.LegacyMessage
import BtcLean.Impl.ISA.Core.LegacyObject
import BtcLean.Impl.ISA.RV64.CoreLegacyCode
import BtcLean.Impl.ISA.RV64.CoreLegacyInput
import BtcLean.Impl.ISA.SerializerWord

/-!
  # The record `Signing`

  The caller's objects and the fixed locals of one legacy signature hash.

  Checked claims: none. The module only states the type for `CoreLegacyFlow`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open CoreSha (Service library saved)
open Core.Sha (Buffered)
open Eval.WitnessHash
open CoreSpend (field_access)

set_option maxRecDepth 65536

/-- The caller's objects and the fixed locals of one legacy signature
hash. -/
structure Signing (p : Permissions) (sp cell guard script data tx : Word) (code : List UInt8)
    (ext : Bool) (body : TxBody) (i : Nat) (method : UInt8) (m : Memory) : Prop
    extends Reading p sp cell guard script data code ext m where
  /-- The transaction with all of its records. -/
  object : Core.Legacy.Object p.readable zone sp m tx body
  /-- The transaction is aligned. -/
  txEven : tx.toNat % 8 = 0
  /-- So are the input records. -/
  inputsEven : (readLE m tx 8).toNat % 8 = 0
  /-- So are the output records. -/
  outputsEven : (readLE m (tx + 24#64) 8).toNat % 8 = 0
  /-- The fixed locals. -/
  locals : Locals m sp i (Core.Legacy.inputCount body method.toUInt32) method
  /-- The index names an input. -/
  valid : i < body.inputs.val.length

end BtcLean.Impl.ISA.RV64.CoreLegacy
