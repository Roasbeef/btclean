import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopStack
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureFields

/-!
  # Resume the locking interpreter after the successful comparison

  The true byte and its temporary header do not alias the opcode count,
  reader or cursor. The additional helper frame lies below these fields.

  Checked claims:
  * The successful comparison preserves the active charge and cursor.
  * After deletion the original caller, reader and two unlocking items remain live.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Publication preserves all the interpreter controls below the
temporary length, both alternate cursors and the next opcode address. -/
theorem Decided.controls {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s ctx) :
    Controls t.mem 3 ctx.flags ∧ readLE t.mem (child sp + 208) 8 = 0x10000 + 24 := by
  have low : ∀ i : Nat, i + 8 ≤ 120 →
      readLE t.mem (child sp + word i) 8 = readLE s.mem (child sp + word i) 8 := by
    intro i hi
    apply run.read
    all_goals exact (show DisjointRead _ _ (child sp) 120 from away (by decide)).field i 8 hi
  obtain ⟨first, last, _⟩ := run.fields pair
  have state := pair.2.2.2.2.2
  obtain ⟨⟨a, b, c⟩, mask, cost, depth, policy, _, _, slots⟩ := state.control
  refine ⟨⟨⟨(low 24 (by decide)).trans a, (low 32 (by decide)).trans b,
    (low 40 (by decide)).trans c⟩, (low 64 (by decide)).trans mask,
    (low 72 (by decide)).trans cost, (low 96 (by decide)).trans depth,
    (low 112 (by decide)).trans policy, first, last,
    slots.after ⟨low 48 (by decide), low 56 (by decide), low 80 (by decide),
      low 88 (by decide)⟩⟩, ?_⟩
  exact (run.read (away (by decide)) (away (by decide)) (away (by decide))
    (away (by decide))).trans state.current

/-- If the saved caller survives the Boolean writes and the stack pop,
the interpreter resumes at CHECKSIG with that caller and the original pair. -/
theorem Decided.activeWith {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s ctx)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520)
    (dropped : DeleteAt (payload 2) 1 (coreRV64EvalScriptBase + 6442) t u)
    (regs : DepthRegs t.regs u.regs)
    (written : u.mem = popped (popSave t.mem t.regs) (headers 4))
    (retainCaller : ∀ r, ctx.caller r s.mem → ctx.caller r u.mem) :
    Active hash [(ptr, signature), (address, key)] array 3 3 (0x10000 + 24) u ctx := by
  have frame : ∀ (a : Word) (n : Nat), DisjointRead (sp + 64) 8 a n →
      DisjointRead popFrame 48 a n → readLE u.mem a n = readLE t.mem a n := by
    intro a n finish gap
    rw [written, popped, finish.read_store]
    exact popSave_frame _ _ _ _ gap
  have low : ∀ i k : Nat, i + k ≤ 1744 →
      readLE u.mem (child sp + word i) k = readLE t.mem (child sp + word i) k := by
    intro i k hi
    apply frame
    all_goals exact (show DisjointRead _ _ (child sp) 1744 from away (by decide)).field i k hi
  obtain ⟨control, cursor⟩ := run.controls pair
  have vec := (run.fields pair).2.2
  have ⟨_, _, _, _, _, keptRegs, image, _⟩ := run
  have old := pair.2.2.2.2.2
  have prior := old.preserved (t := ⟨u.pc, u.regs, s.mem⟩) rfl
    (fun j hj => (regs.1 j hj).trans (keptRegs j hj))
  obtain ⟨r, dst, obj, caller, loop⟩ := prior.caller
  refine ⟨dropped.image image, control.after (fun i hi _ => low i 8 (by omega)),
    prior.baseVersion, ⟨r, dst, obj, retainCaller r caller, loop⟩,
    (low 208 8 (by decide)).trans cursor, ⟨_, vec.after ?_⟩,
    run.stackAfterPopWith pair origin sa kb written⟩
  intro i hi
  apply frame
  all_goals exact (show DisjointRead _ _ (child sp + 312) 24 from away (by decide)).field i 8 hi

/-- After the delete, the interpreter still has the same caller
and two items. Its next reader position selects CHECKSIG. -/
theorem Decided.active (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520)
    (dropped : DeleteAt (payload 2) 1 (coreRV64EvalScriptBase + 6442) t u)
    (regs : DepthRegs t.regs u.regs)
    (written : u.mem = popped (popSave t.mem t.regs) (headers 4)) :
    Active hash [(ptr, signature), (address, key)] array 3 3 (0x10000 + 24) u := by
  refine run.activeWith pair origin.history sa kb dropped regs written ?_
  intro r caller
  have first : PreservesCaller s.mem t.mem := by
    intro a fit low gap
    apply run.read <;> exact callerAway fit low gap (by decide)
  apply (caller.change first).change
  intro a fit low gap
  have finish := callerAway (p := sp + 64) (n := 8) fit low gap (by decide)
  have below := callerAway (p := popFrame) (n := 48) fit low gap (by decide)
  rw [written, popped, finish.read_store]
  exact popSave_frame _ _ _ _ below

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
