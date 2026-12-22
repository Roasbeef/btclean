import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopAllocated

/-!
  # Remove the true comparison vector in the reached RV64 stack

  Core calls the separately linked popstack from EQUALVERIFY only
  on success. Its argument and return link come from the comparison.

  Checked claims:
  * The published item owns a one-byte buffer containing the true byte.
  * The loaded popstack and sized delete return with the two original slots.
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

/-- When the key matches, the third slot owns the byte one with
capacity one. The data and the header survive both publication stores. -/
theorem Decided.trueItem (run : Decided hash signature key ptr address array s t)
    (matchKey : Hash160.hash160 key = hash) :
    Core.Output.Header t.mem (headers 4 + 48) (payload 2) (payload 2 + 1) (payload 2 + 1) ∧
    readLE t.mem (payload 2) 1 = 1 := by
  obtain ⟨_, _, _, _, _, _, _, mem⟩ := run
  rw [mem, decide_eq_true matchKey, commitBoolean, filledBoolean, copiedBoolean, ite_eq_left rfl]
  have put := installedBoolean_header (clearedBoolean s.mem true) true
  obtain ⟨first, _, cap⟩ := put
  change readLE _ (headers 4 + 64) 8 = payload 2 + 1 at cap
  change readLE _ (headers 4 + 48) 8 = payload 2 at first
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (DisjointRead.read_store (away (by decide)) _ _).trans
      ((DisjointRead.read_store (away (by decide)) _ _).trans
        ((DisjointRead.read_store (away (by decide)) _ _).trans first))
  · have gap : DisjointRead (sp + 64) 8 (headers 4 + 56) 8 := away (by decide)
    exact (gap.read_store ..).trans (Scan.read_eight ..)
  · have endAt : DisjointRead (sp + 64) 8 (headers 4 + 64) 8 := away (by decide)
    have slot : DisjointRead (headers 4 + 56) 8 (headers 4 + 64) 8 := away (by decide)
    have buf : DisjointRead (payload 2) 1 (headers 4 + 64) 8 := away (by decide)
    exact (endAt.read_store ..).trans ((slot.read_store ..).trans ((buf.read_store ..).trans cap))
  rw [DisjointRead.read_store (away (by decide)), DisjointRead.read_store (away (by decide))]
  simp [readLE, storeLE]

/-- With the live guard and stack pointer, a matching comparison
deletes the single true byte before the next depth check. -/
theorem Decided.releaseWith {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s ctx)
    (top : t.regs 2 = child sp)
    (cell : readLE t.mem (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028)
    (guard : readLE t.mem 0x6028 8 = 0xc0ffee)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key = hash) :
    ∃ u, DeleteAt (payload 2) 1 (coreRV64EvalScriptBase + 6442) t u ∧
      u.pc = coreRV64EvalScriptBase + 6442 ∧ u.regs 8 = t.regs 8 ∧
      DepthRegs t.regs u.regs ∧ u.mem = popped (popSave t.mem t.regs) (headers 4) := by
  have stack := run.header pair
  have item := (run.trueItem matchKey).1
  obtain ⟨_, pc, pass, _, _, _, image, _⟩ := run
  rw [decide_eq_true matchKey] at pc pass
  obtain ⟨link, arg⟩ := pass rfl
  exact popAllocatedWith (slot := headers 4 + 48) image size cell guard pc link (by decide) top
    arg stack.1 stack.2.1 (by decide) (poolSpan (by decide) |>.mono fun _ h => h.1)
    (by decide) (away (by decide)) (away (by decide)) item.1 (by decide) item.2.2

/-- The comparison call releases exactly one byte and returns to the
jump following popstack with the interpreter registers intact. -/
theorem Decided.release (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key = hash) :
    ∃ u, DeleteAt (payload 2) 1 (coreRV64EvalScriptBase + 6442) t u ∧
      u.pc = coreRV64EvalScriptBase + 6442 ∧ u.regs 8 = t.regs 8 ∧
      DepthRegs t.regs u.regs ∧ u.mem = popped (popSave t.mem t.regs) (headers 4) := by
  obtain ⟨_, _, _, caller, regs⟩ := run.caller pair
  exact run.releaseWith pair regs.1.1 caller.cell caller.key size matchKey

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
