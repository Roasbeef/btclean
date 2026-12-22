import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopActive
import BtcLean.Impl.ISA.RV64.VerifyVectorPopStack
import BtcLean.Impl.ISA.RV64.VerifyVectorPopTrue

/-!
  # The interpreter after removing the comparison bit

  Checked claims:
  * The two-item state preserves the exact consensus word and the locking caller.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word}
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s a b c out : State}
open Core.SequencePool (headers payload)
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (prior)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Publication preserves all the interpreter controls below the
temporary length, both alternate cursors and the next opcode address. -/
theorem Decided.vectorControls {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : VectorAfterPair hash signature key ptr address array s ctx) :
    Controls t.mem 3 ctx.flags ∧ readLE t.mem (child sp + 208) 8 = 0x10000 + 24 := by
  have low : ∀ i : Nat, i + 8 ≤ 120 →
      readLE t.mem (child sp + word i) 8 = readLE s.mem (child sp + word i) 8 := by
    intro i hi
    apply run.read
    all_goals exact (show DisjointRead _ _ (child sp) 120 from away (by decide)).field i 8 hi
  obtain ⟨first, last, _⟩ := run.vectorFields pair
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
theorem Decided.vectorActiveWith {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : VectorAfterPair hash signature key ptr address array s ctx)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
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
    run.vectorStackAfterPopWith pair origin sa kb written⟩
  intro i hi
  apply frame
  all_goals exact (show DisjointRead _ _ (child sp + 312) 24 from away (by decide)).field i 8 hi

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
