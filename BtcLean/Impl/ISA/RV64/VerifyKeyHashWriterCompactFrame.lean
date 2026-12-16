import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactEntry

/-!
  # The RV64 count encoder frame

  The vector counts run directly under the signing caller. The
  output script count starts below the additional 48-byte frame.
  Five doublewords save the caller and the process guard. Stack
  arguments for the individual writes lie below all five slots.

  Checked claims:
  * The frame is confined to 64 bytes immediately below either caller.
  * Each saved register and the guard read back from the actual slots.
  * A write below the saves leaves them unchanged.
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

/-- The count writer allocates a 64-byte frame. -/
def countFrame (nested : Bool) : Word := countTop nested + -64

/-- The link, callee saves and guard as read by the return block. -/
def CountSaved (nested : Bool) (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (countFrame nested + 56) 8 = r 1 ∧ readLE m (countFrame nested + 48) 8 = r 8 ∧
  readLE m (countFrame nested + 40) 8 = r 9 ∧ readLE m (countFrame nested + 32) 8 = r 18 ∧
  readLE m (countFrame nested + 24) 8 = 0xc0ffee

/-- The actual five stores before testing the input size. -/
def countSave (nested : Bool) (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 m (countFrame nested + 32) (r 18)
  let m := store64 m (countFrame nested + 24) 0xc0ffee
  let m := store64 m (countFrame nested + 48) (r 8)
  let m := store64 m (countFrame nested + 56) (r 1)
  store64 m (countFrame nested + 40) (r 9)

/-- All five stores target the same private frame. -/
theorem countSave_frame (m : Memory) (r : Nat → Word) :
    Framed m (countSave nested m r) (countFrame nested) 64 := by
  unfold countSave
  iterate 5
    apply Framed.write
    · cases nested <;> decide
  exact fun _ _ _ => rfl

/-- All five slots retain the values supplied by the caller or guard. -/
theorem countSave_words (m : Memory) (r : Nat → Word) :
    CountSaved nested r (countSave nested m r) := by
  simp (disch := decide) only [CountSaved, countSave, store64, DisjointRead.read_field,
    Scan.read_eight, true_and]

/-- Writes to the region reserved for payloads preserve every saved word. -/
theorem CountSaved.after (h : CountSaved nested r m)
    (frame : Framed m heap (countFrame nested) 24) : CountSaved nested r heap := by
  unfold Framed at frame
  simpa (disch := exact away (by cases nested <;> decide)) only [CountSaved, frame] using h

/-- Any write in the count frame stays below the caller and cannot
touch the receiver, caller saves or checker. -/
theorem count_frame_changes (frame : Framed m heap (countFrame nested) 64) :
    Changes m heap (countTop nested) := by
  intro a n gap _
  cases nested
  · exact frame a n (gap.storeField 272 64 (by decide))
  exact frame a n (gap.storeField 224 64 (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
