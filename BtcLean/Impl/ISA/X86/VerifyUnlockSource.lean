import BtcLean.Impl.ISA.X86.VerifyUnlockCapacity
import BtcLean.Impl.ISA.X86.EvalDupFull

/-!
  # Supplying the two-slot x86-64 OP_DUP handler

  Use the checked locking call and first decode to supply the actual
  stack header and source of OP_DUP. The last slot is 24 bytes past
  the aligned base of the inherited array.

  Checked claims:
  * The closed two-item array supplies the handler's full stack,
    top payload, caller frame and code at the reached memory.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary move fresh ptr buf data stop array address : Word}
  {live : Word → Prop} {response : State → Option State} {s t u v : State}
  {src endSig : Word} {program tail signature key : List UInt8}
  {items : StackItems.Items} {count : Nat}

open Eval.Dup StackItems BtcLean.Impl.ISA.TokenizerImages

/-- From the reached two-item stack and the checked first read,
the handler can duplicate the upper payload with both items live. -/
theorem LockStack.twoSource
    (lock : LockStack p live bias sp low fs canary data stop r m (118 :: tail) array 2
      [(ptr, signature), (address, key)] s)
    (run : CheckedTrace p s v)
    (entry : AtCursor p s.mem s.regs (bias + coreAMD64EvalScriptBase) sp fs (r 9)
      (bias + coreAMD64VerifyScriptBase + 523) (data + 1) stop v)
    (stack : MainStack p live v.mem sp array 2 [(ptr, signature), (address, key)])
    (bound : key.length ≤ 520) :
    Source p (withItems live [(ptr, signature), (address, key)]) v.mem bias sp low fs canary
      (s.regs 7) array address key 2 := by
  have prog := lock.program
  have env := lock.inputs
  obtain ⟨_, _, _, frame, after, _, _, arg, _⟩ := entry
  have guard := (after _ _ (Eval.Numeric.childGap env.copy.depth env.copy.key.2.2.2.1)
    frame.safe).trans (Eval.pending_read _ prog.caller.2.2.1)
  have next : Eval.Payload.Inputs p (withItems live [(ptr, signature), (address, key)])
      v.mem s.regs (bias + coreAMD64EvalScriptBase) sp low fs (r 9) canary data
        (118 :: tail).length :=
    (env.after run guard).extend fun _ h => .inl h
  have member : (address, key) ∈ [(ptr, signature), (address, key)] := by simp
  have source := stack.storage.2.1.fresh member
  have region : Span live sp 1848 := by simpa using env.reserved.frame.field 0 1848 (by decide)
  refine ⟨frame.image, frame.exec, next.reserved.image, next.copy, ?_,
    ⟨prog.access, prog.write, next.reserved.frame, next.reserved.away, frame.safe⟩,
    prog.aligned, arg, ?_, stack.storage.2.2, by decide, stack.storage.1.tail.head,
    ⟨stack.storage.2.1.tail.head.1, bound⟩,
    ⟨source.1.2.1, stack.storage.2.1.span member, (source.apart env.copy.frame).flip,
      (source.apart region).flip⟩⟩
  · rw [show bias + coreAMD64SizedDeleteBase =
        GetOp.deletePC (bias + coreAMD64EvalScriptBase + 0xd3b0) by
      simp only [GetOp.deletePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact next.release
  rw [lock.call.2.2.2.2.2.1, slotEnd array (by decide)]
  exact stack.header

end BtcLean.Impl.ISA.X86.Verify
