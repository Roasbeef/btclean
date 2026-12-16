import BtcLean.Impl.ISA.X86.VerifyUnlockSigResizeStorage
import BtcLean.Impl.ISA.X86.VerifyUnlockSigExit

/-!
  # Returning from signature script growth

    The saved copy of the width is needed in addition to the new size
  word. Follow the guard check, restores and RET at the original link.

  Checked claims:
  * The grown script returns to the builder with its exact fields.
  * The builder can still read its source bounds, width and saved frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer Earlier headers reader)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned last : State}

/-- The checked return from the capacity routine hands the builder the
new script and the original signature arguments. -/
structure Grew (signature : List UInt8) (ptr : Word) (y returned back : State) : Prop where
  /-- The capacity routine publishes the fields and executes the return. -/
  path : ∃ last, PublishedHeader signature ptr returned last ∧ Returns permissions last (· = back)
  /-- The return addresses the instruction after the growth call. -/
  pc : back.pc = coreAMD64BuildSignatureScriptBase + 494
  /-- The stack, thread pointer and direction satisfy the caller's requirements. -/
  frame : back.regs 4 = builderSP ∧ back.fsBase = 0x6000 ∧ back.directionFlag = false
  /-- The builder recovers both copies of the width and the destination. -/
  target : back.regs 3 = pushObject ∧ back.regs 5 = word (Spend.signatureHeader signature).length ∧
    back.regs 13 = word (Spend.signatureHeader signature).length
  /-- The source denotes the original complete signature. -/
  source : back.regs 12 = ptr ∧ back.regs 14 = word signature.length ∧
    back.regs 15 = ptr + word signature.length
  /-- The count is biased and all the original header bytes are in the new allocation. -/
  storage : GrowStorage signature back.mem
  /-- The builder's code remains available after relocation. -/
  image : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript back.mem
  /-- Both the local script and its new reservation are excluded from the protected reads. -/
  reads : BodyReads y.mem back.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked growth routine returns with the new external script
containing the canonical header of the original signature. -/
theorem Allocated.grown
    (a : Allocated array ptr address signature key atPLT returned)
    (req : ResizeEntry signature stub atPLT) (call : PayloadCall signature ptr x stub)
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (cap : AtCapacity signature ptr y x) (size : hash.length = 20)
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ back, Grew signature ptr y returned back := by
  obtain ⟨last, pub⟩ := a.publish req call h cap size large limit
  obtain ⟨guard, bx, bp, low, link⟩ := (a.saved req call large).keep (pub.keep limit)
  have tls := pub.frame.1
  have ret := resizeReturn (fs := last.fsBase) (f := last.flags) pub.code
    (executable (by decide) (by decide +kernel)) pub.frame.2 (readable (by decide))
    (by rw [tls]; exact readable (by decide)) (by rw [tls]; exact guard) (by rw [link]; decide)
  rw [← pub.pc] at ret
  change Returns permissions last _ at ret
  obtain ⟨before, back, steps, decoded, jump, pc, mem, fs, top, obj, width, ptr', off, len,
    hi, _⟩ := ret
  have trace : CheckedTrace permissions returned back := pub.trace.trans (steps.tail jump)
  have args := call.request
  dsimp only at args
  rw [ite_eq_right (by omega)] at args
  refine ⟨back, ⟨last, pub, before, back, steps, decoded, jump, rfl⟩, pc.trans link,
    ⟨top, fs.trans tls, trace.direction.trans a.direction⟩,
    ⟨obj.trans (bx.trans call.object), width.trans (bp.trans args.2.1), off.trans pub.args.1⟩,
    ⟨ptr'.trans (low.trans call.source.1), len.trans pub.args.2.1, hi.trans pub.args.2.2⟩,
    ?_, ?_, ?_⟩
  · rw [mem]
    exact pub.storage (a.header req call cap h.ready.header limit) large limit
  · have ex : UserSpan permissions.executable coreAMD64BuildSignatureScriptBase
        coreAMD64BuildSignatureScript.size := executable (by decide) (by decide +kernel)
    apply Eval.preserve trace _ ex
    rw [a.mem]
    exact Eval.preserve (cap.trace.trans (call.trace.trans req.request.path)) h.image ex
  intro p k spill script buffer
  rw [mem, pub.keep limit _ _ script buffer,
    a.frame req call cap _ _ (spill.storeField 16 56 (by decide))]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
