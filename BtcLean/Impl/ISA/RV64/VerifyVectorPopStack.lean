import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopStack
import BtcLean.Impl.ISA.RV64.VerifyVectorDecisionStack

/-!
  # The stack after removing the result

  Checked claims:
  * The shorter stack retains both original vectors and the reader.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s a out : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After releasing the Boolean the reader and the two input items
remain separate from all bytes reserved by the active caller. -/
theorem Decided.vectorStackAfterPopWith {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : VectorAfterPair hash signature key ptr address array s ctx)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520)
    (written : u.mem = popped (popSave t.mem t.regs) (headers 4)) :
    Eval.Payload.Initial.Slots permissions ctx.reserved u.mem (sp + 56) [(ptr, signature),
      (address, key)]
      array 4 (reader 20) 20 := by
  have arr := (origin.reuse sa kb).1
  subst array
  have head := run.vectorHeader pair
  have gap : DisjointRead popFrame 48 (sp + 56) 24 := away (by decide)
  have moved := head.after (out := popSave t.mem t.regs)
    (fun i hi => popSave_frame _ _ _ _ (gap.field i 8 hi))
  have original := pair.2.2.2.2.2.store
  have last : Span live (sp + 64) 8 := kept (by decide)
  have view : Eval.Payload.Initial.Slots permissions ctx.reserved (popped t.mem (headers 4))
    (sp + 56)
      [(ptr, signature), (address, key)] (headers 4) 4 (reader 20) 20 :=
    ⟨original.pos, original.fits, head.setFinish (headers 4 + 48),
      run.vectorPrefixWith pair origin sa kb last (away (by decide)), original.reader⟩
  rw [written]
  refine ⟨original.pos, original.fits, moved.setFinish (headers 4 + 48),
    view.afterReads ?_, original.reader⟩
  intro a k _ apart
  have finish := apart _ _ (last.mono ctx.sub)
  have below := apart _ _ (ctx.span (a := popFrame) (n := 48) (by decide))
  unfold popped
  erw [finish.read_store, finish.read_store, popSave_frame _ _ _ _ below]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
