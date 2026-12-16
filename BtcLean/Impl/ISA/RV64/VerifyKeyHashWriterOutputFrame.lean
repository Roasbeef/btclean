import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactRun

/-!
  # The RV64 output writer's stack frame

  The linked helper puts its amount below the guard and four
  saved registers. The nested count starts directly below these
  48 bytes and cannot overwrite any of them.

  Checked claims:
  * The helper stores the original amount in its first eight bytes.
  * The five saved words survive calls below this frame.
  * The receiver and all outer saves lie outside these stores.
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
variable {body : TxBody} {i j : Nat} {bytes hash : List UInt8}
  {entry : State} {p : Word} {x : TxOut}
open BtcLean.Serialize


/-- The output writer owns 48 bytes immediately below SignatureHash. -/
def outputFrame : Word := countTop true

/-- The output writer reads back the link, three callee saves
and the process guard at return. -/
def OutputSaved (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (outputFrame + 40) 8 = r 1 ∧ readLE m (outputFrame + 32) 8 = r 8 ∧
  readLE m (outputFrame + 24) 8 = r 9 ∧ readLE m (outputFrame + 16) 8 = r 18 ∧
  readLE m (outputFrame + 8) 8 = 0xc0ffee

/-- The six stores in the output prologue include the actual
amount from x11, copied for the first SHA request. -/
def outputSave (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 m (outputFrame + 16) (r 18)
  let m := store64 m (outputFrame + 32) (r 8)
  let m := store64 m (outputFrame + 8) 0xc0ffee
  let m := store64 m (outputFrame + 24) (r 9)
  let m := store64 m (outputFrame + 0) (r 11)
  store64 m (outputFrame + 40) (r 1)

/-- All six stores stay in the same 48-byte frame. -/
theorem outputSave_frame (m : Memory) (r : Nat → Word) :
    Framed m (outputSave m r) outputFrame 48 := by
  unfold outputSave
  iterate 6
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The saved guard and registers coexist with the eight copied
amount bytes, including a possible sign bit. -/
theorem outputSave_words (m : Memory) (r : Nat → Word) :
    OutputSaved r (outputSave m r) ∧ readLE (outputSave m r) outputFrame 8 = r 11 := by
  have equal : outputFrame = outputFrame + 0 := by decide
  conv => rhs; lhs; arg 2; rw [equal]
  simp (disch := decide) only [OutputSaved, outputSave, store64, DisjointRead.read_field,
    Scan.read_eight, true_and]

/-- The output prologue cannot touch any outer caller word. -/
theorem outputSave_changes (frame : Framed m heap outputFrame 48) : Changes m heap :=
  fun a n gap _ => frame a n (gap.storeField 288 48 (by decide))

/-- A call below the output frame leaves all five saved words in place. -/
theorem OutputSaved.after (old : OutputSaved r m) (change : Changes m heap outputFrame) :
    OutputSaved r heap := by
  unfold Changes at change
  simpa (disch := exact away (by decide)) only [OutputSaved, change] using old

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
