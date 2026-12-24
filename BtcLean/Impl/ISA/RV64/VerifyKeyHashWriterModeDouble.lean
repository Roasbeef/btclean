import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterDouble
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeMessageWitness

/-!
  # RV64 hashes the complete regular message twice

  The measured frame supplies the result pointer, receiver and
  original callee saves to the same fill, finalize and reset path.
  No digest value is a premise of either call.

  Checked claims:
  * Every regular message fits the finalizer bit count.
  * The caller reaches both hash calls and the guarded return.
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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script : List UInt8}
  {signed : Script} {base : Word}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
variable {tx : Tx} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {verdict : Bool}
  {P Q : State → State → Prop}
open Core.Legacy (outputCount)

/-- The weight bound leaves room for lock time, the full method and
the bit count needed by SHA-256. -/
theorem message_fits (limits : Spend.TxLimits body) (small : signed.code.val.length ≤ 10000)
    (path : Spend.SeparatorFree signed.code.val 0) (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i)) :
    (message body i signed.code.val method).length < 2 ^ 61 := by
  have bound :
      (outputs body i (outputCount body i method.toUInt32) method signed).length ≤ 2 ^ 30 :=
    Spend.LegacySigning.output_bound limits small _
  have lock : (Codec.encode body.lockTime).length = 4 := encodeBitVecLE_length _ _
  have tag : (Codec.encode method.toUInt32).length = 4 := encodeBitVecLE_length _ _
  unfold outputs at bound
  rw [message, ← Spend.LegacySigning.code_complete valid regular path, List.length_append,
    List.length_append, lock, tag]
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original caller supplies both the measured fill argument and
the link that returns the double hash after the second finalization. -/
theorem Sending.doubleHash (h : Sending entry body i method bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (args : HashArgs method entry.mem entry.regs) (pc : s.pc = coreRV64SignatureHashBase + 740)
    (fits : bytes.length < 2 ^ 61) :
    DigestThrough entry bytes s (fun _ => True) := by
  have call := OutputLive.fillCallAt h.base h.args.1 h.saved h.writes image size pc args.2.2.1
  have cleared := OutputLive.clearResultAt h.stream call
  exact OutputLive.doubleHashAt image size guard fits cleared
    (fun kept exit result => kept.finishAt image size guard args exit result)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
