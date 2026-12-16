import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeBlankCall

/-!
  # Preservation of the local empty script

  The inline script tag at offset 28 fits between the writer's
  lower frame and the active receiver. Every nested response
  therefore preserves the tag for both checked loads.

  Checked claims:
  * The measured zero survives all nested writes and the guard.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : hash.length = 20}

/-- Each tag load in the linked output helper still sees zero. -/
theorem blank_tag (h : OutputWork entry (hashFrame + 512) bytes s)
    (tag : (readLE entry.mem (hashFrame + 540) 4).truncate 32 = 0) :
    (readLE s.mem (hashFrame + 512 + 28) 4).truncate 32 = 0 := by
  rw [h.changes _ _ (away (by decide)) (away (by decide))]
  exact tag

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
