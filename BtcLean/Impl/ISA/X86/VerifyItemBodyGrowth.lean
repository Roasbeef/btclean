import BtcLean.Impl.ISA.X86.VerifyItemBodyStorage
import BtcLean.Impl.ISA.X86.VerifyUnlockSigGrew
import BtcLean.Impl.ISA.X86.VerifySavedPairBodyGrowth

/-!
  # The checked growth continuation publishes the measured header with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The relocated header retains the original measured bytes.
  * The exact growth return preserves both source cursors and capacity.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer Earlier)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned : State}

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual reply determines the point where the linked helper
publishes the fresh header and enters the common epilogue. -/
theorem publishItemHeader
    (a : KeyHash.Allocated array ptr address signature key atPLT returned)
    (req : ResizeEntry signature stub atPLT)
    (call : PayloadCall signature ptr x stub)
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x) (size : hash.length = 20)
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ last, PublishedHeader signature ptr returned last := by
  have frame := a.frame req call cap
  have loaded : Source hash returned.mem := h.source.after fun _ _ ext =>
    frame _ _ (ext.2.storeField 3744 56 (by decide))
  have code := loaded.resizeCode size
  have ex : UserSpan permissions.executable coreAMD64PrevectorChangeBase
      coreAMD64PrevectorChange.size := executable (by decide) (by decide +kernel)
  have range : 0 < (Spend.signatureHeader signature).length ∧
      (Spend.signatureHeader signature).length ≤ 3 := by
    rw [Spend.signatureHeader_length limit]
    split_ifs <;> decide
  have small := range.2
  have fresh := a.capacity req large limit
  have room := (Spend.signatureCapacity_bounds ((Spend.signatureGrowth limit).mpr large)
    (Spend.signatureTotal limit)).1
  have write : UserSpan permissions.writable signatureBuffer
      (Spend.signatureHeader signature).length :=
    ⟨by have := fresh.2.1.1; omega, fun i hi => fresh.2.1.2 i (by omega)⟩
  have low : pushObject.toNat < 0x10000 := by decide
  have high : signatureBuffer.toNat = 0x4600000 := rfl
  obtain ⟨pc, tls, rsp, obj, amt, old, h13, h14, h15⟩ := a.resumed req call large
  obtain ⟨mid, trace, next, seg, copied, held⟩ :=
    resizeTransfer code ex pc a.pointer (by decide) obj old
      (readable (by omega)) write (separate (by omega) (by omega) (by omega)) range.1 small
  obtain ⟨_, last, finish, target, fs, store, top, width, len, endAt⟩ := resizePublish
    (f := mid.flags) (fs := mid.fsBase) (Eval.preserve trace code ex) ex
    ((held 0 (by decide) (by decide)).trans a.pointer)
    ((held 3 (by decide) (by decide)).trans obj)
    ((held 12 (by decide) (by decide)).trans old)
    ((held 5 (by decide) (by decide)).trans amt) small (writable (by decide) (by decide))
  rw [← next] at finish
  have path := trace.trans finish
  refine ⟨last, path, target, ⟨fs.trans (seg.trans tls), ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨mid.mem, copied, store⟩, Eval.preserve path code ex⟩
  · exact top.trans ((held 4 (by decide) (by decide)).trans rsp)
  · exact width.trans ((held 13 (by decide) (by decide)).trans h13)
  · exact len.trans ((held 14 (by decide) (by decide)).trans h14)
  exact endAt.trans ((held 15 (by decide) (by decide)).trans h15)

/-- The linked growth routine returns with the new external script
containing the canonical header of the original signature. -/
theorem returnItemGrowth
    (a : KeyHash.Allocated array ptr address signature key atPLT returned)
    (req : ResizeEntry signature stub atPLT) (call : PayloadCall signature ptr x stub)
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x) (size : hash.length = 20)
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ back, Grew signature ptr y returned back := by
  obtain ⟨last, pub⟩ := publishItemHeader a req call h cap size large limit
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

/-- The actual growth branch returns with the relocated header,
the original signature bounds and separate writable storage. -/
theorem ItemSignatureHeader.growth
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x)
    (earlier : Earlier live [(ptr, signature), (address, key)])
    (slots : array = Core.SequencePool.headers 4)
    (size : hash.length = 20) (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    ∃ back, GrownPath array ptr address signature key y x back ∧
      SeparateBuffer array ptr address signature key := by
  obtain ⟨stub, call⟩ := startItemGrowth cap h large limit
  obtain ⟨atPLT, req⟩ := requestItemStorage call h cap size large limit
  obtain ⟨returned, alloc⟩ := req.allocate earlier slots large limit
  obtain ⟨back, path⟩ := returnItemGrowth alloc req call h cap size large limit
  exact ⟨back, ⟨stub, atPLT, returned, call, req, alloc, path⟩,
    separateBuffer alloc req large limit⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
