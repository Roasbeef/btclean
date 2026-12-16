import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactStart
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactBytes

/-!
  # State retained through the nested RV64 count writes

  All inserted bytes come from the checked argument stores.
  The saved frame and guard pointer remain available even if Write
  reuses its private stack and clobbers all its volatile registers.

  Checked claims:
  * The initial five doubleword stores establish the invariant.
  * An argument store below the slots preserves it.
  * Every framed SHA reply advances the stream and keeps the slots.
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
variable {hash bytes : List UInt8} {ret : Word} {n : Nat}

variable {chunk : List UInt8}

/-- The saved caller, stable registers and hash stream at each
intermediate point of the CompactSize helper. -/
structure CompactLive (nested : Bool) (entry : State) (bytes : List UInt8) (t : State) : Prop where
  /-- The active stack still starts at the local count frame. -/
  top : t.regs 2 = countFrame nested
  /-- The linked process guard pointer is still live. -/
  guard : t.regs 18 = 0x6028
  /-- The helper leaves the other callee saves intact. -/
  held : CountHeld entry.regs t.regs
  /-- The saved return link, guard and registers still occupy their slots. -/
  saved : CountSaved nested entry.regs t.mem
  /-- Every change stays below the immediate caller or inside the SHA receiver. -/
  changes : Changes entry.mem t.mem (countTop nested)
  /-- The receiver represents exactly the submitted prefix. -/
  stream : Core.Sha.Buffered t.mem context bytes

/-- Saving the caller preserves its existing hash state. -/
theorem CompactEntry.live (h : CompactEntry bytes n ret s nested)
    (top : t.regs 2 = countFrame nested) (ptr : t.regs 18 = 0x6028) (held : CountHeld s.regs t.regs)
    (mem : t.mem = countSave nested s.mem s.regs) : CompactLive nested s bytes t := by
  have frame : Framed s.mem t.mem (countFrame nested) 64 := by rw [mem]; exact countSave_frame _ _
  exact ⟨top, ptr, held, by rw [mem]; exact countSave_words _ _,
    count_frame_changes frame, h.stream.after frame (away (by cases nested <;> decide))⟩

/-- The next argument store preserves all saved words and SHA state. -/
theorem CompactLive.store (h : CompactLive nested s bytes t)
    (top : u.regs 2 = countFrame nested) (ptr : u.regs 18 = 0x6028) (held : CountHeld t.regs u.regs)
    (frame : Framed t.mem u.mem (countFrame nested) 24) : CompactLive nested s bytes u := by
  have change : Changes t.mem u.mem (countTop nested) :=
    by
      intro a k gap _
      cases nested
      · exact frame a k (gap.storeField 272 24 (by decide))
      exact frame a k (gap.storeField 224 24 (by decide))
  exact ⟨top, ptr, fun j hj => (held j hj).trans (h.held j hj),
    h.saved.after frame, h.changes.trans change,
    h.stream.after frame (away (by cases nested <;> decide))⟩

/-- For every SHA response the exact requested bytes enter the
receiver and every count helper save and caller slot survives. -/
theorem CompactLive.returned (h : CompactLive nested s bytes t)
    (request : Request bytes chunk ret t) (reply : Reply t u) :
    u.pc = ret ∧ ParserKept t.regs u.regs ∧ CompactLive nested s (bytes ++ chunk) u := by
  obtain ⟨pc, _, keep, stream⟩ := request.returned reply
  refine ⟨pc, keep, (keep 2 (by decide)).trans h.top, (keep 18 (by decide)).trans h.guard,
    ?_, ?_, h.changes.trans (request.changes reply
      (by rw [h.top]; cases nested <;> decide)), stream⟩
  · intro j hj
    refine (keep j ?_).trans (h.held j hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at *
    omega
  have frame (a : Word) (k : Nat) := request.keeps reply (a := a) (n := k)
  rw [h.top] at frame
  simpa (disch := exact away (by cases nested <;> decide)) only [CountSaved, frame] using h.saved

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
