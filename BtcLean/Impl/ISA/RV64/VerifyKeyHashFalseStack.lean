import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultPublish

/-!
  # The one-element false stack

  A false Script value occupies a slot even though it has no data.
  Both the outer allocation size and the null header matter later
  when VerifyScript destroys the stack.

  Checked claims:
  * The complete update has a bounded write footprint and preserves the caller.
  * One null vector occupies the first slot of the retained four-slot array.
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

/-- Before a possible byte copy, the destination header and temporary
length already describe the selected Boolean. -/
def initializedSlot (m : Memory) (bit : Bool) : Memory :=
  resultVector (clearResultSlot m bit) bit

/-- Preparing the slot changes only the first vector header and the
temporary length word. -/
theorem initializedSlot_read {a : Word} (m : Memory) (bit : Bool)
    (slot : DisjointRead (headers room.slots) 24 a n)
    (scratch : DisjointRead (child sp + 120) 8 a n) :
    readLE (initializedSlot m bit) a n = readLE m a n := by
  have first : DisjointRead (headers room.slots) 8 a n := by
    simpa using slot.storeField 0 8 (by decide)
  rw [initializedSlot, resultVector_frame _ _ _ _ slot]
  unfold clearResultSlot
  erw [scratch.read_store, (slot.storeField 16 8 (by decide)).read_store,
    (slot.storeField 8 8 (by decide)).read_store, first.read_store]

/-- Complete memory after consuming the two operands and publishing
a null first vector with no payload allocation. -/
def falseStack (m : Memory) : Memory :=
  appendResult (initializedSlot (emptyItems m (headers room.slots)) false) false

/-- All reads outside the end pointer, the result slot and the length
word are unchanged across operand removal and false publication. -/
theorem falseStack_read {a : Word} (m : Memory)
    (slot : DisjointRead (headers room.slots) 24 a n)
    (scratch : DisjointRead (child sp + 120) 8 a n)
    (endAt : DisjointRead (sp + 64) 8 a n) :
    readLE (falseStack m) a n = readLE m a n := by
  unfold falseStack appendResult
  erw [endAt.read_store, (slot.storeField 8 8 (by decide)).read_store,
    initializedSlot_read _ _ slot scratch, emptyItems, endAt.read_store]

/-- The verification caller's save area is disjoint from all three
locations that the interpreter may change after the helper returns. -/
theorem falseStack_caller (m : Memory) : PreservesCaller m (falseStack m) := by
  intro a fit low stack
  apply falseStack_read
  all_goals first
    | exact callerAway fit low stack (by decide)
    | exact baseAway (by omega)

/-- The vector contains one occupied slot in the original
allocation. Its single element has null start, end and limit. -/
theorem falseStack_header {last : Word}
    (stack : Core.Output.Header m (sp + 56) (headers room.slots) (headers room.slots + 48) last) :
    Core.Output.Header (falseStack m) (sp + 56) (headers room.slots) (headers room.slots + 24)
      last ∧
    Core.Output.Header (falseStack m) (headers room.slots) 0 0 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (falseStack_read m (baseAway (by decide)) (away (by decide))
      (away (by decide))).trans stack.1
  · exact readLE_store64 ..
  · exact (falseStack_read m (baseAway (by decide)) (away (by decide))
      (away (by decide))).trans stack.2.2
  have old := resultVector_header (clearResultSlot (emptyItems m (headers room.slots)) false) false
  unfold falseStack appendResult initializedSlot
  refine ⟨?_, ?_, ?_⟩
  · erw [DisjointRead.read_store (awayBase (by decide)),
      DisjointRead.read_store (afterBase (by decide))]
    exact old.1
  · erw [DisjointRead.read_store (awaySlot (by decide)), readLE_store64]
    rfl
  erw [DisjointRead.read_store (awaySlot (by decide)),
    DisjointRead.read_store (slotApart (by decide))]
  exact old.2.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
