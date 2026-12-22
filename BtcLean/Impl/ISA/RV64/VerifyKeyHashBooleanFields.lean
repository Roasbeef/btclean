import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanFilled

/-!
  # Protected fields around the Boolean copy

  Before Core publishes its result, the array end and the saved
  opcode are read again. They do not overlap any of the writes.

  Checked claims:
  * The copy preserves every read disjoint from the slot, scratch word and byte.
  * In particular it preserves the array end and the saved opcode.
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

/-- Filling a Boolean can change only the spare slot, the saved
length and one byte of the released digest buffer. -/
theorem filledBoolean_read {a : Word} {n : Nat} (m : Memory) (bit : Bool)
    (slot : DisjointRead (headers 4 + 48) 24 a n)
    (scratch : DisjointRead (child sp + 120) 8 a n)
    (data : DisjointRead (payload 2) 1 a n) :
    readLE (filledBoolean m bit) a n = readLE m a n := by
  have copied : ∀ heap, readLE (copiedBoolean heap bit) a n = readLE heap a n := by
    intro heap
    cases bit
    · rfl
    exact data.read_store ..
  rw [filledBoolean, copied, installedBoolean_frame _ _ _ _ slot]
  unfold clearedBoolean
  erw [scratch.read_store, (slot.storeField 16 8 (by decide)).read_store,
    (slot.storeField 8 8 (by decide)).read_store, (slot.storeField 0 8 (by decide)).read_store]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two remaining slots still determine the stack end, and
the saved opcode still selects EQUALVERIFY. -/
theorem Filled.fields {ctx : LoopFrame}
    (run : Filled hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s ctx) :
    readLE t.mem (sp + 64) 8 = headers 4 + 48 ∧
    readLE t.mem (child sp + 204) 4 = 136 := by
  obtain ⟨⟨_, ready, _⟩, _, _, _, _, _, _, _, _, mem⟩ := run
  obtain ⟨_, _, _, code, _, state⟩ := pair
  have finish := state.store.header.2.1
  rw [ready.1] at finish
  rw [mem]
  exact ⟨(filledBoolean_read _ _ (away (by decide)) (away (by decide))
    (away (by decide))).trans finish, (filledBoolean_read _ _ (away (by decide))
    (away (by decide)) (away (by decide))).trans code⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
