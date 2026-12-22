import BtcLean.Impl.ISA.RV64.VerifyKeyHashDecisionStack
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureCaller

/-!
  # Release the two allocated items under a false Boolean

  An empty Boolean has a null data pointer. VerifyScript traverses its
  header without calling sized delete, then deallocates the header array
  and verifies its saved guard.

  Checked claims:
  * The null pointer survives the error and the interpreter epilogue.
  * The public return restores the verifier registers and preserves status 11.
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

open VerifySequenceFixture (regs releases)

/-- The false Boolean has a null data pointer after the status
store, regardless of the verifier's flag word. -/
theorem Decided.nullHeader [supplied : Core.CallerMemory (BitVec 64)] {heap : Memory}
    (run : Decided hash signature key ptr address array s t)
    (mem : heap = storeLE 4 t.mem 0x4000 11)
    (different : Hash160.hash160 key ≠ hash) :
    readLE heap (headers 4 + 48) 8 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, written⟩ := run
  have err : DisjointRead 0x4000 4 (headers 4 + 48) 8 := away (by decide)
  have finish : DisjointRead (sp + 64) 8 (headers 4 + 48) 8 := away (by decide)
  have slot : DisjointRead (headers 4 + 56) 8 (headers 4 + 48) 8 := away (by decide)
  rw [mem, err.read_store, written, decide_eq_false different, commitBoolean]
  erw [finish.read_store, slot.read_store]
  exact (installedBoolean_header (clearedBoolean s.mem false) false).1

/-- On a mismatch the final header in the vector still contains a
null data pointer when the interpreter returns to VerifyScript. -/
theorem EqualFailure.empty (failure : EqualFailure hash t out)
    (run : Decided hash signature key ptr address array s t)
    (different : Hash160.hash160 key ≠ hash) :
    readLE out.mem (headers 4 + 48) 8 = 0 := by
  obtain ⟨_, _, _, _, _, _, mem⟩ := failure
  exact run.nullHeader mem different

/-- Destruction releases both allocated items and the array, skips the
null item and returns false with the comparison error intact. -/
theorem EqualFailure.finish (failure : EqualFailure hash t out)
    (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s)
    (origin : FromHandler sig hash signature key ptr address array fresh z)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520)
    (size : hash.length = 20) (different : Hash160.hash160 key ≠ hash) :
    Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase sp array 4
      [(ptr, signature), (address, key)] out (fun w =>
        w.pc = regs 1 ∧ GetOp.Restored regs w.regs ∧ w.regs 10 = 0 ∧
        (readLE w.mem 0x4000 4).truncate 32 = 11 ∧ Keeps live out.mem w.mem) := by
  have arr := (origin.reuse sa kb).1
  subst array
  obtain ⟨env, start, path, pc, ready, mem⟩ := failure.start size
  have ⟨_, _, _, _, _, status, written⟩ := failure
  have empty := failure.empty run different
  have err : Span live 0x4000 4 := kept (by decide)
  have stack : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have head : Core.Output.Header out.mem (sp + 56) (headers 4)
      (headers 4 + 72) (headers 4 + 96) := by
    rw [written]
    exact (run.header pair).after fun i hi => (stack.field i 8 hi).read_store ..
  have original : Eval.Payload.Appended permissions live out.mem (headers 4) 4
      [(ptr, signature), (address, key)] := by
    rw [written]
    exact run.prefix pair origin sa kb err (away (by decide))
  rw [← mem] at env head empty original
  obtain ⟨items, owned, slots⟩ := original
  obtain ⟨back, drop, before, w, trace, ret, step, link, restore, result, same⟩ :=
    Verify.finishStackNull (items := [(ptr, signature), (address, key)]) (capacity := 4)
      (array := headers 4) (response := respond) env pc ready.1 ready.2.1 ready.2.2
      head empty (by simp) (by simp) slots owned items (releases _ _ _ _)
  rw [mem] at same
  refine ⟨start, back, path, pc, drop, before, w, trace, ret, step, link, restore, result, ?_, same⟩
  rw [same.read err]
  exact status

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
