import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeTrailerWrite

/-!
  # RV64 writes the transaction lock time and full method

  Both measured arguments refer to the same selected transaction
  and the saved method from the original signing call.

  Checked claims:
  * The lock-time word comes from the installed transaction.
  * The last four bytes contain all the bits of the method.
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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}
variable {addr ret : Word} {chunk : List UInt8}

/-- The first trailer write appends the selected transaction's
lock time, preserving the saved method and its return address. -/
theorem Sending.lockTime (h : Sending entry tx.body i method bytes s)
    (image : ScriptImage (supplied := caller tx i coin) script entry.mem)
    (size : script.length ≤ 10000) (limits : TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (pc : s.pc = coreRV64SignatureHashBase + 710) (fits : bytes.length + 4 < 2 ^ 64) :
    WriteThrough bytes (Codec.encode tx.body.lockTime) (coreRV64SignatureHashBase + 726) s
      fun out => out.pc = coreRV64SignatureHashBase + 726 ∧
        Sending entry tx.body i method (bytes ++ Codec.encode tx.body.lockTime) out := by
  let supplied := caller tx i coin
  have current := h.writes.image image
  have header := (Core.Legacy.fields limits selected (current.keepsCaller size)).2.toHeaderAt
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  have path := lockTimeCall mapped ex h.base.1 h.args.1 h.args.2.1
  rw [← pc] at path
  refine h.trailer image size path ⟨by decide, ex.2.field 726 2 (by decide)⟩ ?_
    ⟨readable (by decide), away (by decide), away (by decide)⟩
    (header.lockTime_copy (wordCopy_read _ _ _)) (encodeBitVecLE_length _ _) fits
  exact fun _ _ gap => (gap.storeField 64 4 (by decide)).read_store _ _

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The second trailer write appends the original method from the
saved argument, then returns to the digest initialization site. -/
theorem Sending.tag (h : Sending entry body i method bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (mode : entry.regs 14 = word method.toNat)
    (pc : s.pc = coreRV64SignatureHashBase + 726) (fits : bytes.length + 4 < 2 ^ 64) :
    WriteThrough bytes (Codec.encode method.toUInt32) (coreRV64SignatureHashBase + 740) s
      fun out => out.pc = coreRV64SignatureHashBase + 740 ∧
        Sending entry body i method (bytes ++ Codec.encode method.toUInt32) out := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, full⟩ := h.saved
  have path := tagCall mapped ex h.base.1 h.args.1 (full.trans mode)
  rw [← pc] at path
  refine h.trailer image size path ⟨by decide, ex.2.field 740 2 (by decide)⟩ ?_
    ⟨readable (by decide), away (by decide), away (by decide)⟩
    (Core.Legacy.method_copy (method := method.toUInt32) (tagCopy _ method))
    (encodeBitVecLE_length _ _) fits
  exact fun _ _ gap => (gap.storeField 56 4 (by decide)).read_store _ _

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
