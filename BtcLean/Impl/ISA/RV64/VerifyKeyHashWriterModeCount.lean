import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModePass
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptScanned

/-!
  # The measured signing-script count on RV64

  Each count response continues through the second token pass on
  the original selected script, including a singleton vector.

  Checked claims:
  * Both passes finish and the count extends the current input prefix.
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
  {base : Word}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos : Nat} {second : Bool}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A selected outpoint reaches the second exhausted reader with
the independent script length appended to its signing prefix. -/
theorem Cursor.scan (h : Cursor entry body i j method bytes s)
    (source : ScriptSource script code base entry) (pc : s.pc = pointReturn method)
    (off : anyoneCanPay method.toUInt32 → readLE s.mem hashFrame 8 = word (104 * i))
    (chosen : j = selectedInput i method.toUInt32)
    (fits : bytes.length + 5 < 2 ^ 64) :
    ScannedThrough bytes code s (ReaderDone base entry body i j method
      (bytes ++ CompactSize.encode (UInt64.ofNat code.length)) code true) := by
  obtain ⟨t, path, site, _, live⟩ := h.firstScan source pc off chosen
  obtain ⟨mapped, ex⟩ := (live.live.writes.image source.image).signatureHash source.size
  have len := (source.ready live.live.writes (Nat.zero_le _)).1
  obtain ⟨call, run, target, link, ctx, arg, regs, held, mem⟩ :=
    scanLengthAt mapped ex live.live.regs live.regs len
  rw [← site] at run
  have atCall := live.move regs held mem
  have bound := source.held.1.bound
  have request : CompactEntry bytes code.length (coreRV64SignatureHashBase + 460) call :=
    ⟨target, regs.1, ⟨link, by decide, ex.2.field 460 2 (by decide)⟩, ⟨ctx, arg⟩,
      by omega, atCall.live.stream, fits, atCall.live.writes.guard source.guard⟩
  refine ⟨call, path.trans run,
    (request.run (atCall.live.writes.image source.image) source.size).extend ?_⟩
  intro back post _
  exact (atCall.count post).secondScan source post.pc

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
