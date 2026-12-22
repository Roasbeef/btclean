import BtcLean.Impl.ISA.RV64.VerifyKeyHashControl
import BtcLean.Impl.ISA.RV64.VerifyVectorOrigin

/-!
  # Retaining the flags across both hash computations

  Checked claims:
  * Both method pairs preserve the state of the interpreter and its consensus word.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)

set_option maxRecDepth 65536

open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u t : State} {one two three : Memory}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State} {fourth : Memory}
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The constructor preserves the control words and actual flag
argument of any locking call whose state satisfies the recorded entry condition. -/
theorem VectorWriting.controlFrom {start : State → Prop} {flags : Word}
    (entry : VectorWriting sig hash signature key ptr address array fresh x start)
    (initial : ∀ t, start t → LoopData t.mem flags) :
    LoopData x.mem flags := by
  obtain ⟨s, _, ret, _, _, _, _, before, init, _, mem, _⟩ := entry.prior
  obtain ⟨ready, enter, _⟩ := before
  obtain ⟨buffer, _, published, _⟩ := ready
  obtain ⟨prior, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, clear, _⟩ := buffer
  obtain ⟨_, _, _, _, _, built, _⟩ := published
  obtain ⟨_, _, _, _, _, _, _, _, _, writes, _⟩ := enter
  obtain ⟨_, _, _, _, _, _, effect, _⟩ := init
  apply (initial s prior).after
  intro i hi
  have callee : DisjointRead (child sp + -32) 32 (child sp) 352 := away (by decide)
  have sha : DisjointRead receiver 104 (child sp) 352 := away (by decide)
  have localVec : DisjointRead (child sp + 816) 24 (child sp) 352 := away (by decide)
  have dst : DisjointRead (reader 20) 20 (child sp) 352 := away (by decide)
  rw [mem, effect, constructed_read _ (callee.field i 8 hi) (sha.field i 8 hi),
    writes _ _ (sha.field i 8 hi), built,
    Eval.Hash.outside ret.mem (localVec.field i 8 hi) (dst.field i 8 hi)]
  exact clear _ _ (localVec.field i 8 hi)

/-- All four method responses and the second constructor preserve
the same controls as the first call, for an arbitrary flag argument. -/
theorem VectorRipemdFinalizing.keepControl {start : State → Prop} {flags : Word}
    (run : VectorRipemdFinalizing sig hash signature key ptr address array
      fresh one two three x z v w u t start) (fourth : Memory) (ctrl : LoopData x.mem flags) :
    LoopData (ripemdFinalized fourth t).mem flags := by
  apply ctrl.after
  intro i hi
  have low : DisjointRead 0x7000 scratchSize (child sp) 352 := away (by decide)
  have sha : DisjointRead receiver 104 (child sp) 352 := away (by decide)
  have temp : DisjointRead intermediate 32 (child sp) 352 := away (by decide)
  have ri : DisjointRead ripemdReceiver 96 (child sp) 352 := away (by decide)
  have dst : DisjointRead (reader 20) 20 (child sp) 352 := away (by decide)
  exact run.read fourth (low.field i 8 hi) (sha.field i 8 hi) (temp.field i 8 hi)
    (ri.field i 8 hi) (dst.field i 8 hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
