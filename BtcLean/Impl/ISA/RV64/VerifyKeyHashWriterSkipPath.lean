import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSkipBack
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactRun

/-!
  # The complete empty script path on RV64

  The caller reaches WriteCompactSize with the cleared temporary.
  After every accepted reply the same empty field directs execution
  to the original sequence, with no script payload.

  Checked claims:
  * The linked helper appends exactly CompactSize zero.
  * The machine resumes at +656 with the same row offset.
  * A concrete return exists for every established path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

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
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}


variable {P Q : State → Prop}

/-- The sequence writer receives the original row offset, both
indices and the current SHA stream. -/
def AtSequence (entry : State) (body : TxBody) (i j : Nat) (bytes : List UInt8)
    (s : State) : Prop :=
  s.pc = coreRV64SignatureHashBase + 656 ∧ readLE s.mem hashFrame 8 = word (104 * j) ∧
    InputCursor entry body i j bytes s

/-- The caller issues a checked zero-count call and follows every
return through the two empty-script tests. -/
def SkipThrough (bytes : List UInt8) (s : State) (next : State → Prop) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧
    CompactThrough bytes 0 (coreRV64SignatureHashBase + 618) call fun back =>
      ∃ out, CheckedTrace permissions back out ∧ next out

/-- Further work from the sequence site preserves the zero count
and both checked caller traces. -/
theorem SkipThrough.extend (h : SkipThrough bytes s P)
    (step : ∀ {out}, P out → Q out) : SkipThrough bytes s Q := by
  obtain ⟨call, path, count⟩ := h
  refine ⟨call, path, count.extend ?_⟩
  rintro back _ ⟨out, run, done⟩
  exact ⟨out, run, step done⟩

/-- The measured empty script call has an actual successor. -/
theorem SkipThrough.witness (h : SkipThrough bytes s P) : ∃ out, P out := by
  obtain ⟨_, _, count⟩ := h
  obtain ⟨_, _, out, _, done⟩ := count.witness
  exact ⟨out, done⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- On a nonselected row the two checked caller blocks and the
actual count encoder append a single zero byte before the sequence. -/
theorem InputCursor.skip (h : InputCursor entry body i j bytes s)
    (image : ScriptImage script entry.mem) (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (size : script.length ≤ 10000) (chosen : i < 2 ^ 15) (walk : j < 2 ^ 15) (other : j ≠ i)
    (pc : s.pc = coreRV64SignatureHashBase + 588) (fits : bytes.length + 5 < 2 ^ 64) :
    SkipThrough bytes s (AtSequence entry body i j (bytes ++ CompactSize.encode 0)) := by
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
  exact ⟨out, run, site, by rw [saved, readLE_store64], live.offsetStore after _ saved⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
