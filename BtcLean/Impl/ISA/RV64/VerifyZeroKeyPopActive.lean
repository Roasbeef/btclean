import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPopStack

/-!
  # The CHECKSIG loop after a successful comparison

  Checked claims:
  * The interpreter retains the original two items and the verifier caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open Tokenizer (word)

variable {r : Nat → Word}
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s a b c out : State}
open Core.SequencePool (headers payload)
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (prior)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- If the saved caller survives the Boolean writes and the stack pop,
the interpreter resumes at CHECKSIG with that caller and the original pair. -/
theorem Decided.emptyActiveWith {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : VectorAfterPair hash signature key ptr address array s ctx)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520)
    (dropped : DeleteAt (payload 2) 1 (coreRV64EvalScriptBase + 6442) t u)
    (regs : DepthRegs t.regs u.regs)
    (written : u.mem = popped (popSave t.mem t.regs) (headers 4))
    (retainCaller : ∀ r, ctx.caller r s.mem → ctx.caller r u.mem) :
    VectorActive hash [(ptr, signature), (address, key)] array 3 3 (0x10000 + 24) u ctx := by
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
  obtain ⟨control, cursor⟩ := run.vectorControls pair
  have vec := (run.vectorFields pair).2.2
  have ⟨_, _, _, _, _, keptRegs, image, _⟩ := run
  have old := pair.2.2.2.2.2
  have prior := old.preserved (t := ⟨u.pc, u.regs, s.mem⟩) rfl
    (fun j hj => (regs.1 j hj).trans (keptRegs j hj))
  obtain ⟨r, dst, obj, caller, loop⟩ := prior.caller
  refine ⟨dropped.image image, control.after (fun i hi _ => low i 8 (by omega)),
    prior.baseVersion, ⟨r, dst, obj, retainCaller r caller, loop⟩,
    (low 208 8 (by decide)).trans cursor, ⟨_, vec.after ?_⟩,
    run.emptyStackAfterPopWith pair origin sa kb written⟩
  intro i hi
  apply frame
  all_goals exact (show DisjointRead _ _ (child sp + 312) 24 from away (by decide)).field i 8 hi

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
