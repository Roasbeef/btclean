import BtcLean.Impl.ISA.RV64.VerifyZeroKeyDecisionThrough
import BtcLean.Impl.ISA.RV64.VerifyVectorPopActive

/-!
  # The surviving signature and empty key

  Checked claims:
  * Publishing and popping the equality bit keeps the original pair and reader live.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

open VerifySequenceFixture (kept live)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {v u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s a b out : State}
open Core.SequencePool (headers payload)
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both unlocking items remain in the first two slots after publication
and any single store to the live set outside those slots. -/
theorem Decided.emptyPrefixWith {ctx : LoopFrame} {a : Word} {n : Nat} {value : Word}
    (run : Decided hash signature key ptr address array s t)
    (pair : VectorAfterPair hash signature key ptr address array s ctx)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) (active : Span live a n)
    (awayFrom : DisjointRead a n (headers 4) 48) :
    Eval.Payload.Initial.Entries permissions ctx.reserved (storeLE n t.mem a value) array 4
      [(ptr, signature), (address, key)] := by
  have space := origin.booleanSpace sa kb
  obtain ⟨arr, _, _⟩ := origin.reuse sa kb
  subst array
  obtain ⟨_, _, _, _, _, state⟩ := pair
  obtain ⟨contents, owned, slots⟩ := state.store.contents
  refine ⟨contents.after (Core.StackItems.headersOfReads ?_)
      ((owned.restrict ctx.sub).protectedReads ?_),
    owned, slots⟩
  · intro i k fit
    change i + k ≤ 48 at fit
    have stack : DisjointRead (sp + 64) 8 (headers 4) 48 := away (by decide)
    have slot : DisjointRead (headers 4 + 48) 24 (headers 4) 48 := away (by decide)
    have temp : DisjointRead (child sp + 120) 8 (headers 4) 48 := away (by decide)
    have data : DisjointRead (payload 2) 1 (headers 4) 48 := away (by decide)
    rw [(awayFrom.field i k fit).read_store]
    exact run.read (stack.field i k fit) (slot.field i k fit) (temp.field i k fit)
      (data.field i k fit)
  intro b k held gap
  rw [(gap _ _ active).read_store]
  exact run.read (gap _ _ (kept (by decide))) ((slots.apart
    (held.mono fun _ => Core.StackItems.mono ctx.sub)).storeField 48 24 (by decide))
    (gap _ _ (kept (by decide)))
    (space.apart (held.mono fun _ h => .inl (Core.StackItems.mono (fun _ hh => .inl hh) h)))

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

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
theorem Decided.emptyStackAfterPopWith {ctx : LoopFrame}
    (run : Decided hash signature key ptr address array s t)
    (pair : VectorAfterPair hash signature key ptr address array s ctx)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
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
      run.emptyPrefixWith pair origin sa kb last (away (by decide)), original.reader⟩
  rw [written]
  refine ⟨original.pos, original.fits, moved.setFinish (headers 4 + 48),
    view.afterReads ?_, original.reader⟩
  intro a k _ apart
  have finish := apart _ _ (last.mono ctx.sub)
  have below := apart _ _ (ctx.span (a := popFrame) (n := 48) (by decide))
  unfold popped
  erw [finish.read_store, finish.read_store, popSave_frame _ _ _ _ below]

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
