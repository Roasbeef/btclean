import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactWrites
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactReturn
import BtcLean.Impl.ISA.RV64.Guard

/-!
  # The returned RV64 count encoder

  The helper resumes at its own link after the last SHA call.
  It reloads the guard pointer's target and the saved caller slots.
  The matched guard permits the return to either caller.

  Checked claims:
  * Each final link reaches the epilogue and the caller's exact link.
  * The caller sees the measured signing stream and all callee saves.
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

variable {nested : Bool}
variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {script bytes : List UInt8} {ret : Word} {n : Nat}

/-- A completed count call returns to its caller with the indicated
stream, callee saves and memory outside its write regions unchanged. -/
structure CompactPost (s : State) (ret : Word) (bytes : List UInt8) (t : State)
    (nested : Bool := false) : Prop where
  /-- The destination is the original return link. -/
  pc : t.pc = ret
  /-- The callee restores all registers required by the caller. -/
  kept : ParserKept s.regs t.regs
  /-- Private scratch and the SHA receiver bound all writes. -/
  changes : Changes s.mem t.mem (countTop nested)
  /-- The receiver contains the complete new stream. -/
  stream : Core.Sha.Buffered t.mem context bytes

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Any of the three epilogue entries returns to the original caller
without changing the completed hash prefix. -/
theorem CompactEntry.finish {result : List UInt8} (h : CompactEntry bytes n ret s nested)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (live : CompactLive nested s result t)
    (pc : t.pc = coreRV64WriteCompactSizeBase + 174 ∨
      t.pc = coreRV64WriteCompactSizeBase + 154 ∨ t.pc = coreRV64WriteCompactSizeBase + 90) :
    ∃ u, CheckedTrace permissions t u ∧ CompactPost s ret result u nested := by
  obtain ⟨mapped, ex⟩ := compactText (live.changes.parent.writes.image image) size
  have even : s.regs 1 &&& ~~~1 = s.regs 1 := by
    rw [h.link.1]
    simpa using Guard.aligned_add (off := 0) h.link.2.1 (by decide)
  obtain ⟨u, run, atLink, kept, mem⟩ := compactReturn mapped ex pc live.top live.guard
    live.held h.top even live.saved (live.changes.parent.writes.guard h.guard)
  exact ⟨u, run, atLink.trans h.link.1, kept, by rw [mem]; exact live.changes,
    by rw [mem]; exact live.stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
