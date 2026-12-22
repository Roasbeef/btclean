import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLiteralSpare

/-!
  # The same allocation and bulk call with fewer protected bytes

  The concrete calls retain the saved interval as well as the
  original reader, caller and slots. The ordinary placement
  lemma needs only the latter part of their guarantee.

  Checked claims:
  * The reached allocator and copy calls satisfy the original insertion contract.
  * The header publication retains the wider protected reads.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open Core.SequencePool (reader)
open StackItems (Items)
open Eval.Payload (SpareInputs SpareCalls SpareStack spareLive)

variable {items : Items} {ready placed : State} {hash : List UInt8} {m out : Memory}

private theorem prior (items : Items) (x : Word)
    (h : spareLive (pushLive items) (Core.SequencePool.headers 4) 4 x) :
    spareLive (insertionLive items) (Core.SequencePool.headers 4) 4 x :=
  h.imp_left .inl

/-- The checked allocator edge, library request and return from the
same call satisfy the three-item spare insertion contract. -/
theorem insertionCalls
    (layout : SpareInputs permissions (pushLive items) ready.mem 0 sp (sp + 1984#64)
      (Core.SequencePool.headers 4) (reader 20) 3 4 20 hash)
    (calls : SpareCalls permissions
      (spareLive (insertionLive items) (Core.SequencePool.headers 4) 4)
      respond 0 move sp (reader 20) (Core.SequencePool.payload 3) 20 ready placed) :
    SpareCalls permissions (spareLive (pushLive items) (Core.SequencePool.headers 4) 4)
      respond 0 move sp (reader 20) (Core.SequencePool.payload 3) 20 ready placed := by
  obtain ⟨mid, alloc, transfer⟩ := calls
  refine ⟨mid, alloc.restrict (prior items), ?_⟩
  rw [Eval.Payload.SpareViaCopy, ite_eq_right (by decide)] at transfer ⊢
  obtain ⟨back, ⟨call, path, request, top, link, dst, src, reply, resume, moved⟩, rest⟩ :=
    transfer
  obtain ⟨pc, bound, align, access, _, ret, bulk, size, len, rd, _, wr, fresh⟩ := request
  refine ⟨back, ⟨call, path, ⟨pc, bound, align, access, ?_, ret, bulk, size, len, rd, ?_,
    wr, fresh.mono (fun x hx y => hx (prior items x y))⟩, top, link, dst, src, reply,
    ⟨resume.1, resume.2.1, resume.2.2.1, resume.2.2.2.1,
      fun x h => resume.2.2.2.2 x (prior items x h)⟩, moved⟩, rest⟩
  · rw [top]
    exact layout.link.2.2.1.mono fun _ h => .inl h
  rw [src]
  exact layout.source.2.1.mono fun _ h => .inl h

/-- The fourth slot now owns the commitment. The same publication
retains every protected read of the original locking invocation. -/
theorem insertionStack
    (layout : SpareInputs permissions (insertionLive items) m 0 sp (sp + 1984#64)
      (Core.SequencePool.headers 4) (reader 20) 3 4 20 hash)
    (stack : SpareStack (insertionLive items) sp (sp + 1984#64) (Core.SequencePool.headers 4)
      (reader 20) (Core.SequencePool.payload 3) 3 4 20 m out hash) :
    SpareStack (pushLive items) sp (sp + 1984#64) (Core.SequencePool.headers 4)
      (reader 20) (Core.SequencePool.payload 3) 3 4 20 m out hash ∧ LiteralKeeps m out := by
  refine ⟨⟨stack.head, stack.item, stack.prior, stack.reader, stack.active,
    fun _ _ span => stack.effects _ _ (span.mono (prior items))⟩, ?_⟩
  intro a k gap
  have held : Span (insertionLive items) a k := by
    refine ⟨gap.1.1, fun i hi => ?_⟩
    rcases gap.1.2 i hi with caller | saved
    · exact .inl ⟨.inl (.inl caller), (gap.2.1.storeField 4080 16 (by decide)) i hi⟩
    exact .inr saved
  exact stack.effects _ _ (held.mono fun _ h => .inl h) (gap.2.1.storeField 4096 8 (by decide))
    (gap.2.2.2.1.storeField 4 8 (by decide)) (gap.2.2.2.2.1.storeField 8 8 (by decide))
    (layout.slot.2 held)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
