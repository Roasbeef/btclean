import BtcLean.Impl.ISA.X86.VerifyUnlockSigResizeFrame

/-!
  # The input registers after malloc

    The actual request and the allocator's callee-save obligations
  determine the size and both byte addresses. The one-word return
  link resumes execution at +128 of the capacity helper.

  Checked claims:
  * The entire requested capacity, including room for the payload,
    belongs to this allocation.
  * RBX holds the direct object and RAX holds the fresh buffer.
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

/-- The fresh extent covers the measured capacity of the actual encoding. -/
theorem Allocated.capacity
    (a : Allocated array ptr address signature key atPLT returned)
    (req : ResizeEntry signature stub atPLT)
    (large : 27 < signature.length) (limit : signature.length ≤ 520) :
    Core.Heap.Fresh (signatureLive array ptr address signature key)
      (UserPermit permissions.readable) (UserPermit permissions.writable)
      0 0 signatureBuffer (Spend.signatureCapacity (Script.pushEncoding signature).length) := by
  have size := (Spend.signatureCapacity_bounds ((Spend.signatureGrowth limit).mpr large)
    (Spend.signatureTotal limit)).2.1
  have fresh := a.fresh
  rwa [req.request.count, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at fresh

/-- At the loaded link, the original object and count, measured capacity
and preserved registers agree with the actual allocation request. -/
theorem Allocated.resumed
    (a : Allocated array ptr address signature key atPLT returned)
    (req : ResizeEntry signature stub atPLT)
    (call : PayloadCall signature ptr x stub)
    (large : 27 < signature.length) :
    returned.pc = coreAMD64PrevectorChangeBase + 128 ∧
    returned.fsBase = 0x6000 ∧ returned.regs 4 = resizeSP ∧
    returned.regs 3 = pushObject ∧
    returned.regs 5 = word (Spend.signatureCapacity (Script.pushEncoding signature).length) ∧
    returned.regs 12 = word (Spend.signatureHeader signature).length ∧
    returned.regs 13 = word (Spend.signatureHeader signature).length ∧
    returned.regs 14 = word signature.length ∧ returned.regs 15 = ptr + word signature.length := by
  have args := call.request
  dsimp only at args
  rw [ite_eq_right (by omega)] at args
  obtain ⟨_, _, width, obj, _⟩ := args
  obtain ⟨pc, top, fs, keep, _⟩ := a.abi
  obtain ⟨rbx, bp, h⟩ := req.request.data
  obtain ⟨off, len, hi⟩ := req.request.kept
  refine ⟨pc.trans req.link.2.1, fs.trans (req.request.tls.trans call.tls), ?_,
    (keep 3 (by decide)).trans (rbx.trans obj), (keep 5 (by decide)).trans bp,
    (keep 12 (by decide)).trans h, (keep 13 (by decide)).trans (off.trans width),
    (keep 14 (by decide)).trans (len.trans call.source.2.1),
    (keep 15 (by decide)).trans (hi.trans call.source.2.2)⟩
  change returned.regs 4 = atPLT.regs 4 + 8 at top
  rw [top, req.request.top]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
