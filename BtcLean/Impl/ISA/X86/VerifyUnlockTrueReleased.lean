import BtcLean.Impl.ISA.X86.VerifyUnlockTrueReader

/-!
  # The x86-64 locking script releases its reader

  The interpreter leaves the nonempty item available to VerifyScript.
  Both caller frames and both heap allocations must survive deletion.

  Checked claims:
  * The checked release leaves the one-byte true item, caller and success status intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload reader headers)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open Eval.Checker
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

open Core.StackItems (regionSpan headersOfReads)

/-- The interpreter resumes at its epilogue with the true item live
after dropping the now-empty reader vector. -/
structure TrueReleased (hash : List UInt8) (array : Word) (next back : State)
    (deep : Bool := false) : Prop where
  /-- The interpreter released the full original reader allocation. -/
  via : Eval.Payload.ViaDelete permissions (trueLive array) respond
    coreAMD64EvalScriptBase sp (reader 20) 20 next back
  /-- The guard and register reloads are next. -/
  pc : back.pc = coreAMD64EvalScriptBase + 1438
  /-- The segment base and frame registers remain intact. -/
  regs : back.fsBase = 0x6000 ∧ back.regs 4 = sp ∧ back.regs 5 = sp + 1840 ∧ back.regs 14 = 1
  /-- The true result and its header allocation remain owned. -/
  stack : MainStack permissions live back.mem sp array 4 [(payload 2, [1])]
  /-- The original saved registers and return links survive. -/
  caller : Caller back.mem
  /-- The locking program and loader images survive. -/
  source : Source hash back.mem deep
  /-- The interpreter reports successful execution. -/
  ok : (readLE back.mem (registers 9) 4).truncate 32 = 0

/-- The increment, report and release preserve the main vector,
its one-byte result and both caller frames. -/
theorem AtTrue.released
    (h : AtTrue hash signature key ptr address array v u done next copy deep)
    (size : hash.length = 20) :
    ∃ back, TrueReleased hash array next back deep := by
  obtain ⟨_, back, via, loc, tls, top, bp, yes, keep⟩ := h.freeReader size
  have same (a k) (span : Span (trueLive array) a k)
      (link : DisjointRead (sp - 8) 8 a k) (pos : DisjointRead (sp + 108#64) 4 a k)
      (status : DisjointRead (registers 9) 4 a k) :
      readLE back.mem a k = readLE next.mem a k :=
    (keep _ _ span link).trans (Eval.final_read pos (fun _ => status))
  obtain ⟨contents, owned, slots⟩ := h.stack.storage
  have sub : ∀ x, live x → trueLive array x := fun _ x => .inl (.inl x)
  refine ⟨back, via, loc, ⟨tls, top, bp, yes⟩,
    ⟨h.stack.nonempty, h.stack.fits, h.stack.header.after ?_,
      contents.after (headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩,
    h.caller.after ?_, h.source.after ?_, ?_⟩
  · intro i hi
    apply same
    · exact ((held (a := sp + 1984#64) (n := 24) (by decide)).field i 8 hi).mono sub
    all_goals exact (show DisjointRead _ _ (sp + 1984#64) 24 from
        separate (by decide) (by decide) (by decide)).field i 8 hi
  · intro i k bound
    have fit := bound.trans (by decide : 24 ≤ 96)
    have full : Span (trueLive array) array 96 :=
      (regionSpan live slots.2.2.2.1.le).mono fun _ x => .inl x
    exact same _ _ (full.field i k fit)
      ((h.stack.apart (held (by decide))).field i k fit)
      ((h.stack.apart (held (by decide))).field i k fit)
      ((h.stack.apart (held (by decide))).field i k fit)
  · intro a k span gap
    refine same _ _ (span.mono ?_) (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))
      (gap _ _ (held (by decide)))
    intro x hx
    rcases hx with orig | ⟨item, member, byte⟩
    · exact sub _ orig
    rw [List.mem_singleton] at member
    subst item
    exact .inr byte
  · intro a k span scratch write _ status
    exact same _ _ (span.mono sub) (scratch.storeField 4096 8 (by decide))
      (write.storeField 108 4 (by decide)) status
  · intro a k ext
    exact same _ _ (ext.1.1.mono sub) (ext.2.storeField 4096 8 (by decide))
      (ext.1.2.2.1.storeField 108 4 (by decide)) (ext.1.2.2.2 (by decide))
  rw [keep _ _ ((held (by decide)).mono sub)
    (separate (by decide) (by decide) (by decide)), Eval.reportSuccess, ite_eq_right (by decide)]
  rw [Btcd.RiscV.readLE_store32]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
