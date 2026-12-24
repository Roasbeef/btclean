import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeSkip

/-!
  # The empty RV64 input script and sequence branch

  The original local empty script is tested after the CompactSize
  call. Each response recovers the original mode comparison.

  Checked claims:
  * A nonselected row appends exactly the one-byte zero count.
  * The real branch retains either the zero-store site or the saved offset.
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

/-- Every caller reaches its own sequence site, retaining
the original byte offset whenever the next load will need it. -/
def OtherSequence (entry : State) (body : TxBody) (i j : Nat) (method : UInt8)
    (bytes : List UInt8) (s : State) : Prop :=
  s.pc = coreRV64SignatureHashBase + (if clears method then 870 else 656) ∧
  (¬ clears method → readLE s.mem hashFrame 8 = word (104 * j)) ∧
  Cursor entry body i j method bytes s

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- On a nonselected row the two checked caller blocks and the
actual count encoder append a single zero byte before the sequence. -/
theorem Cursor.skip (h : Cursor entry body i j method bytes s)
    (image : ScriptImage script entry.mem) (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (size : script.length ≤ 10000) (chosen : i < 2 ^ 15) (walk : j < 2 ^ 15) (other : j ≠ i)
    (pc : s.pc = coreRV64SignatureHashBase + 588) (fits : bytes.length + 5 < 2 ^ 64) :
    SkipThrough bytes s (OtherSequence entry body i j method (bytes ++ CompactSize.encode 0)) := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  obtain ⟨call, path, target, link, ctx, arg, regs, mem⟩ :=
    skipCall mapped ex h.regs chosen walk other
  rw [← pc] at path
  have atCall := h.localStore regs (by rw [mem]; exact zeroScript_frame _)
  have request : CompactEntry bytes 0 (coreRV64SignatureHashBase + 618) call :=
    ⟨target, regs.1, ⟨link, by decide, ex.2.field 618 2 (by decide)⟩, ⟨ctx, arg⟩,
      by decide, atCall.stream, fits, atCall.writes.guard guard⟩
  refine ⟨call, path, (request.run (atCall.writes.image image) size).extend ?_⟩
  intro back post _
  have live := atCall.advance post.kept post.changes.inputs post.stream
  have zero : readLE back.mem (hashFrame + 532) 4 = 0 := by
    rw [post.changes _ _ (away (by decide)) (away (by decide)), mem, zeroScript_length]
  obtain ⟨loaded, exec⟩ := (live.writes.image image).signatureHash size
  obtain ⟨out, run, site, after, saved⟩ := skipBack loaded exec live.regs live.slots zero
  rw [← post.pc] at run
  refine ⟨out, run, site, ?_, ?_⟩
  · intro kept
    rw [saved, ite_eq_right kept, readLE_store64]
  split at saved
  · exact ⟨after, by rw [saved]; exact live.saved, by rw [saved]; exact live.slots,
      by rw [saved]; exact live.writes, by rw [saved]; exact live.stream⟩
  exact live.offsetStore after _ saved

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
