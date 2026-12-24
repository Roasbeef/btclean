import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptPass

/-!
  # RV64 script count between two linked scans

  The count call and the script payload share their iterator
  storage. Each continuation starts at the caller state left by
  the previous call, allowing any permitted SHA scratch state.

  Checked claims:
  * The linked count writer appends the processed script length.
  * The second scan finishes with the counted prefix intact.
  * A concrete execution exists through both scans.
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

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {base ptr address array : Word} {key : List UInt8} {method : UInt8}


variable {P Q : State → Prop}

/-- Follow a complete initial scan, a measured count and a second
scan. The second pass starts from the helper's real return. -/
def ScannedThrough (bytes code : List UInt8) (s : State) (next : State → Prop) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧
    CompactThrough bytes code.length (coreRV64SignatureHashBase + 460) call fun back =>
      ∃ out, CheckedTrace permissions back out ∧ next out

/-- Extending a scan proof preserves every measured count path. -/
theorem ScannedThrough.extend (h : ScannedThrough bytes code s P)
    (step : ∀ {out}, P out → Q out) : ScannedThrough bytes code s Q := by
  obtain ⟨call, path, count⟩ := h
  refine ⟨call, path, count.extend ?_⟩
  rintro back _ ⟨out, run, done⟩
  exact ⟨out, run, step done⟩

/-- The count admits a response reaching the end of the second pass. -/
theorem ScannedThrough.witness (h : ScannedThrough bytes code s P) : ∃ out, P out := by
  obtain ⟨_, _, count⟩ := h
  obtain ⟨_, _, out, _, done⟩ := count.witness
  exact ⟨out, done⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A selected outpoint reaches the second exhausted reader with
the independent script length appended to its signing prefix. -/
theorem InputCursor.scan (h : InputCursor entry body i i bytes s)
    (source : ScriptSource script code base entry) (pc : s.pc = coreRV64SignatureHashBase + 588)
    (fits : bytes.length + 5 < 2 ^ 64) :
    ScannedThrough bytes code s (ScanDone base entry body i
      (bytes ++ CompactSize.encode (UInt64.ofNat code.length)) code true) := by
  obtain ⟨t, path, site, _, live⟩ := h.firstScan source pc
  obtain ⟨mapped, ex⟩ := (live.live.writes.image source.image).signatureHash source.size
  have len := (source.ready live.live.writes (Nat.zero_le _)).1
  obtain ⟨call, run, target, link, ctx, arg, regs, held, mem⟩ :=
    scanLength mapped ex live.live.regs live.regs len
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
