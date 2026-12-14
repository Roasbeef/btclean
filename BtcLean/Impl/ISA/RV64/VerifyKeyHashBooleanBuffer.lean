import BtcLean.Impl.ISA.RV64.VerifyKeyHashPrepareBoolean

/-!
  # The new RV64 Boolean header

  The interpreter allocates space only for a nonempty Boolean.
  The source lies outside all three pointer stores.

  Checked claims:
  * The static source survives and the new header starts empty.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

/-- An empty source gives a null destination. A singleton uses
the one-byte allocation returned at the true branch's link. -/
def booleanDestination (bit : Bool) : Word := if bit then payload 2 else 0

/-- The start and end initially coincide. Capacity is determined
by the length loaded back from the frame after either branch. -/
def installedBoolean (m : Memory) (bit : Bool) : Memory :=
  let dest := booleanDestination bit
  store64 (store64 (store64 m (headers 4 + 48) dest) (headers 4 + 56) dest)
    (headers 4 + 64) (dest + booleanLength bit)

/-- Initializing the result changes only its single 24-byte header. -/
theorem installedBoolean_frame (m : Memory) (bit : Bool) :
    Framed m (installedBoolean m bit) (headers 4 + 48) 24 := by
  intro a n gap
  unfold installedBoolean
  erw [(gap.storeField 16 8 (by decide)).read_store,
    (gap.storeField 8 8 (by decide)).read_store, (gap.storeField 0 8 (by decide)).read_store]

/-- The header and byte lengths loaded from the selected static
vector are unchanged by initialization of the result header. -/
theorem installedBoolean_source {bit : Bool}
    (src : Core.Output.Header m (booleanVector bit) (booleanStart bit)
      (booleanStart bit + booleanLength bit) (booleanStart bit + booleanLength bit)) :
    Core.Output.Header (installedBoolean m bit) (booleanVector bit) (booleanStart bit)
      (booleanStart bit + booleanLength bit) (booleanStart bit + booleanLength bit) := by
  have gap : DisjointRead (headers 4 + 48) 24 (booleanVector bit) 24 := by
    cases bit <;> exact away (by decide)
  exact src.after fun i hi => installedBoolean_frame m bit _ _ (gap.field i 8 hi)

/-- At this point the header is empty even on a match. Copying
the true byte before advancing the end is a separate operation. -/
theorem installedBoolean_header (m : Memory) (bit : Bool) :
    Core.Output.Header (installedBoolean m bit) (headers 4 + 48)
      (booleanDestination bit) (booleanDestination bit)
      (booleanDestination bit + booleanLength bit) := by
  unfold installedBoolean Core.Output.Header
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, store64,
    DisjointRead.read_field, Scan.read_eight, true_and]
  exact ⟨Scan.read_eight .., Scan.read_eight ..⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
