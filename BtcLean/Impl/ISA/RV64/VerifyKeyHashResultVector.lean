import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultClear

/-!
  # The first CHECKSIG vector in the retained array

  The final stack vector can reuse the first of the four slots.
  Its initial end equals its start even when space was allocated.

  Checked claims:
  * The three stores set the initial end and exact capacity.
  * The source vector and other slots remain untouched.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers payload)
open TokenizerImages (coreRV64OperatorNewBase)
open VerifySequencePool (respond)
open Eval.Dup (LoopRegs)

variable {bit : Bool}

variable [room : StackRoom (BitVec 64)]

/-- The stack slot receives begin, initial end and allocation end,
with the first two equal until publication. -/
def resultVector (m : Memory) (bit : Bool) : Memory :=
  let dst := booleanDestination bit
  store64 (store64 (store64 m (headers room.slots) dst) (headers room.slots + 8) dst)
    (headers room.slots + 16) (dst + booleanLength bit)

/-- Constructing the result only touches the first 24-byte slot. -/
theorem resultVector_frame (m : Memory) (bit : Bool) :
    Framed m (resultVector m bit) (headers room.slots) 24 := by
  intro a n gap
  unfold resultVector
  erw [(gap.storeField 16 8 (by decide)).read_store,
    (gap.storeField 8 8 (by decide)).read_store]
  have first : DisjointRead (headers room.slots) 8 a n := by
    simpa using gap.storeField 0 8 (by decide)
  exact first.read_store ..

/-- The source header remains readable after the three destination stores. -/
theorem resultVector_source
    (src : Core.Output.Header m (booleanVector bit) (booleanStart bit)
      (booleanStart bit + booleanLength bit) (booleanStart bit + booleanLength bit)) :
    Core.Output.Header (resultVector m bit) (booleanVector bit) (booleanStart bit)
      (booleanStart bit + booleanLength bit) (booleanStart bit + booleanLength bit) := by
  have gap : DisjointRead (headers room.slots) 24 (booleanVector bit) 24 := by
    cases bit <;> exact baseAway (by decide)
  exact src.after fun i hi => resultVector_frame m bit _ _ (gap.field i 8 hi)

/-- The three pointers in the new vector represent an empty destination
with space for exactly the selected number of bytes. -/
theorem resultVector_header (m : Memory) (bit : Bool) :
    Core.Output.Header (resultVector m bit) (headers room.slots)
      (booleanDestination bit) (booleanDestination bit)
      (booleanDestination bit + booleanLength bit) := by
  simp (disch := first
    | (apply slotApart; decide)
    | (apply baseApart; decide)
    | (apply afterBase; decide)) only [Core.Output.Header,
    resultVector, store64, DisjointRead.read_store, Scan.read_eight, true_and]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
