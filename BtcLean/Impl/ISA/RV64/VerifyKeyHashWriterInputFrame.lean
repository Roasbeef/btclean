import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputStart

/-!
  # RV64 input-loop spills and protected caller words

  Writes during the loop may touch the current byte offset, the
  temporary words, the SHA receiver or private scratch. None of
  these ranges overlap the loop metadata or the checker's saves.

  Checked claims:
  * Setup writes the expected metadata and preserves all saves.
  * Each permitted update preserves these words and the higher frames.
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
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize

/-- The slots needed by the full-vector input loop on SIGHASH_ALL. -/
def InputFields (body : TxBody) (m : Memory) : Prop :=
  readLE m (hashFrame + 8) 8 = 1 ∧ readLE m (hashFrame + 16) 8 = 0 ∧
  readLE m (hashFrame + 24) 8 = word body.inputs.val.length ∧
  readLE m (hashFrame + 32) 8 = hashFrame + 152 ∧
  readLE m (hashFrame + 40) 8 = -1 ∧
  readLE m (hashFrame + 64) 8 = hashFrame + 144

/-- Setup leaves the effective count and both masks untouched and
sets the expected new words. -/
theorem inputSetup_fields (mode : readLE m (hashFrame + 8) 8 = 1)
    (flag : readLE m (hashFrame + 16) 8 = 0)
    (count : readLE m (hashFrame + 24) 8 = word body.inputs.val.length) (i : Nat) :
    InputFields body (inputSetup m i) := by
  simp (disch := decide) only [InputFields, inputSetup, store64, DisjointRead.read_field,
    Scan.read_eight, mode, flag, count, true_and]

/-- The setup stores leave the checker link and every caller save intact. -/
theorem inputSetup_saved (old : HashSaved r m) (i : Nat) : HashSaved r (inputSetup m i) := by
  simpa (disch := decide) only [HashSaved, inputSetup, store64, DisjointRead.read_field] using old

/-- The four setup stores stay in the 48 bytes starting at offset 32. -/
theorem inputSetup_frame (m : Memory) (i : Nat) :
    Framed m (inputSetup m i) (hashFrame + 32) 48 := by
  intro a n gap
  unfold inputSetup
  exact ((gap.storeField 8 8 (by decide)).read_store _ _).trans
    (((gap.storeField 32 8 (by decide)).read_store _ _).trans
      (((gap.storeField 0 8 (by decide)).read_store _ _).trans
        ((gap.storeField 40 8 (by decide)).read_store _ _)))

/-- The low region ends after the active offset. The upper region
starts past the last pointer and ends just below the saved canary. -/
def InputChanges (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead 0x7000 (hashFrame.toNat + 8 - 0x7000) a n →
    DisjointRead (hashFrame + 72) 640 a n → readLE heap a n = readLE m a n

/-- Consecutive updates to the same two regions preserve the same reads. -/
theorem InputChanges.trans {result : Memory} (h : InputChanges m heap)
    (k : InputChanges heap result) : InputChanges m result :=
  fun a n low high => (k a n low high).trans (h a n low high)

/-- The hash receiver and private callee stack fit within the loop regions. -/
theorem Changes.inputs (h : Changes m heap) : InputChanges m heap :=
  fun a n low high => h a n (low.storeField 0 (hashFrame.toNat - 0x7000) (by decide))
    (high.storeField 536 104 (by decide))

/-- Loop updates leave the checker stack and its caller intact. -/
theorem InputChanges.writes (h : InputChanges m heap) : PubWrites m heap :=
  fun a n gap => h a n (gap.storeField 0 (hashFrame.toNat + 8 - 0x7000) (by decide))
    (gap.storeField 408 640 (by decide))

/-- Loop updates preserve every saved word of the signature checker. -/
theorem InputChanges.saved (h : InputChanges m heap) (old : HashSaved r m) : HashSaved r heap := by
  unfold InputChanges at h
  simpa (disch := exact away (by decide)) only [HashSaved, h] using old

/-- Loop updates preserve all six live metadata words. -/
theorem InputChanges.fields (h : InputChanges m heap) (old : InputFields body m) :
    InputFields body heap := by
  unfold InputChanges at h
  simpa (disch := exact away (by decide)) only [InputFields, h] using old

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
