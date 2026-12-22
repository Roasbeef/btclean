import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopTrue

/-!
  # The two original slots after removing a true comparison

  The stack size and allocation capacity are different. Removing the
  result leaves two occupied slots in the four-slot allocation, with
  the prior reader buffer still separate from both items.

  Checked claims:
  * The saved frame and new stack end preserve the complete prefix.
  * The caller can reuse the original reader and stack allocations.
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

/-- After releasing the Boolean the reader and the two input items
remain separate from all bytes reserved by the active caller. -/
theorem Decided.stackAfterPopWith {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s ctx)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520)
    (written : u.mem = popped (popSave t.mem t.regs) (headers 4)) :
    Store permissions ctx.reserved u.mem (sp + 56) [(ptr, signature), (address, key)]
      array 4 (reader 20) 20 := by
  have arr := (origin.reuse sa kb).1
  subst array
  have head := run.header pair
  have gap : DisjointRead popFrame 48 (sp + 56) 24 := away (by decide)
  have moved := head.after (out := popSave t.mem t.regs)
    (fun i hi => popSave_frame _ _ _ _ (gap.field i 8 hi))
  have original := pair.2.2.2.2.2.store
  have last : Span live (sp + 64) 8 := kept (by decide)
  have view : Store permissions ctx.reserved (popped t.mem (headers 4)) (sp + 56)
      [(ptr, signature), (address, key)] (headers 4) 4 (reader 20) 20 :=
    ⟨original.pos, original.fits, head.setFinish (headers 4 + 48),
      run.prefixWith pair origin sa kb last (away (by decide)), original.reader⟩
  rw [written]
  refine ⟨original.pos, original.fits, moved.setFinish (headers 4 + 48),
    view.afterReads ?_, original.reader⟩
  intro a k _ apart
  have finish := apart _ _ (last.mono ctx.sub)
  have below := apart _ _ (ctx.span (a := popFrame) (n := 48) (by decide))
  unfold popped
  erw [finish.read_store, finish.read_store, popSave_frame _ _ _ _ below]

/-- Publication followed by removal leaves the two original vectors
in the same array. All reader and allocation ownership transfers. -/
theorem Decided.stackAfterPop (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520)
    (written : u.mem = popped (popSave t.mem t.regs) (headers 4)) :
    Store permissions live u.mem (sp + 56) [(ptr, signature), (address, key)]
      array 4 (reader 20) 20 := by
  exact run.stackAfterPopWith pair origin.history sa kb written

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
