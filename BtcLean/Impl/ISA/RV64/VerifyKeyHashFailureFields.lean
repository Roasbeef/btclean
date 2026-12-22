import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureReport

/-!
  # The RV64 status word and saved callers

  The verifier’s error field lives below both frames. The status
  store therefore preserves all saved registers and both guards.

  Checked claims:
  * Reporting failure preserves the original call and both live return frames.
  * The alternate stack is empty and the temporary reader retains its allocation.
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

/-- Writing the status field leaves the two guard reads, the
empty verifier backup and both register save areas unchanged. -/
theorem Caller.status (caller : Caller r m) (code : Word) :
    Caller r (storeLE 4 m 0x4000 code) := by
  have inner : DisjointRead 0x4000 4 (child sp) 1744 := away (by decide)
  have outer : DisjointRead 0x4000 4 sp 720 := away (by decide)
  have guard : DisjointRead 0x4000 4 0x6028 8 := away (by decide)
  have cell : DisjointRead 0x4000 4 (coreRV64EvalScriptBase + 0x6bba48) 8 := away (by decide)
  obtain ⟨saved, entered, same⟩ := caller.inner
  refine ⟨caller.call, ⟨saved, entered, same.trans ?_⟩, caller.outer.after ?_, ?_,
    (cell.read_store _ _).trans caller.cell, (guard.read_store _ _).trans caller.key,
    ((outer.field 8 8 (by decide)).read_store _ _).trans caller.plain⟩
  · intro off _ hi
    simpa using (inner.field off.toNat 8 hi).read_store m code
  · intro off _ hi
    simpa using (outer.field off.toNat 8 hi).read_store m code
  exact ⟨((outer.field 80 8 (by decide)).read_store _ _).trans caller.copy.1,
    ((outer.field 88 8 (by decide)).read_store _ _).trans caller.copy.2.1,
    ((outer.field 96 8 (by decide)).read_store _ _).trans caller.copy.2.2⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Neither publishing the result nor testing it changes the
alternate stack cursors or the temporary reader. -/
theorem Decided.fields {ctx : LoopFrame} (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s ctx) :
    readLE t.mem (child sp + 336) 8 = 0 ∧ readLE t.mem (child sp + 344) 8 = 0 ∧
    Core.Output.Header t.mem (child sp + 312) (reader 20) (reader 20) (reader 20 + 20) := by
  obtain ⟨_, _, _, _, vec, state⟩ := pair
  obtain ⟨_, _, _, _, _, first, last, _⟩ := state.control
  have stored : ∀ i n : Nat, i + n ≤ 40 →
      readLE t.mem (child sp + 312 + word i) n =
        readLE s.mem (child sp + 312 + word i) n := by
    intro i n hi
    apply run.read
    all_goals exact (show DisjointRead _ _ (child sp + 312) 40 from away (by decide)).field i n hi
  exact ⟨(stored 24 8 (by decide)).trans first, (stored 32 8 (by decide)).trans last,
    vec.after fun i hi => stored i 8 (by omega)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
