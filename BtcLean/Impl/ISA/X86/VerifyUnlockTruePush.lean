import BtcLean.Impl.ISA.X86.VerifyUnlockTrueReady
import BtcLean.Impl.ISA.X86.EvalCheckerRejoinTrue

/-!
  # The true x86-64 CHECKSIG push

  The allocation used by the caller is disjoint from the header,
  reader and interpreter. The loaded Boolean vector supplies its byte.

  Checked claims:
  * The returned byte is outside every still-live allocation.
  * The checked copy publishes an item and reaches the depth check.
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

/-- The empty header array's first slot is outside all live ranges. -/
theorem TrueReady.apart
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep)
    {a : Word} {k : Nat} (span : Span live a k) : DisjointRead array 24 a k := by
  obtain ⟨_, call, _⟩ := h.via
  simpa using (call.inputs.start.stack.apart span).flip.storeField 0 24 (by decide)

/-- The true byte stays fresh against the caller, reader and array
after the two original operands are removed. -/
theorem TrueReady.byte
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep) :
    DataAllocation (withRegion (withRegion live (reader 20) 20) array 96)
      permissions (payload 2) 1 := by
  obtain ⟨_, call, _⟩ := h.via
  exact Core.StackItems.restrictFresh call.space fun _ hx => hx.imp_left Or.inl

/-- The saved link and spare header miss the original main vector. -/
theorem TrueReady.header
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep) :
    Core.Output.Header alloc.mem (sp + 1984#64) array array (array + 96#64) := by
  obtain ⟨_, call, _⟩ := h.via
  apply call.inputs.head.after
  have span : Span live (sp + 1984#64) 24 := held (by decide)
  have gap : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  exact fun i hi => h.keep (span.field i 8 hi) (gap.field i 8 hi)

/-- The successful path obtains the initialized true byte, executes
the copy and reaches the depth check with the new first item exposed. -/
theorem TrueReady.push
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep)
    (size : hash.length = 20) :
    ∃ next, CheckedTrace permissions alloc next ∧ next.pc = coreAMD64EvalScriptBase + 638 ∧
      next.fsBase = 0x6000 ∧ Eval.Live sp (registers 6) next.regs ∧
      next.mem = putTrue alloc.mem array (payload 2) (sp + 1984#64) := by
  obtain ⟨_, call, _⟩ := h.via
  have before := call.inputs
  have src := before.start.source.after before.reads.1
  have loaded : Source hash alloc.mem deep :=
    src.after fun _ _ safe => h.keep safe.1.1 (safe.2.storeField 4096 8 (by decide))
  have static := (loaded.globals size).1.1
  have one : alloc.mem truthByte = 1 := static.2 0 (by decide)
  have truth : readLE alloc.mem truthByte 1 = 1 := by rw [Btcd.RiscV.readByte, one]; rfl
  have head := (before.reads.2 160 8 (by decide)).trans before.start.main
  have op := (before.reads.2 180 4 (by decide)).trans before.start.opcode
  have space : UserSpan permissions.writable array 24 := by
    simpa [UserSpan] using before.start.stack.storage.2.2.2.1.field 0 24 (by decide)
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  obtain ⟨dst, src, arg, len⟩ := h.args
  obtain ⟨_, next, steps, pc, tls, rsp, rbp, kept, mem⟩ :=
    endTrue h.code h.pc ex h.regs.2.1 dst src arg len
      ((h.keep (held (by decide)) (separate (by decide) (by decide) (by decide))).trans head)
      h.header.2.1
      ((h.keep (held (by decide)) (separate (by decide) (by decide) (by decide))).trans op)
      static.1 truth (readable (by decide)) (readable (by decide)) (readable (by decide))
      ⟨readable (by decide), h.byte.2.1⟩ space (writable (by decide) (by decide))
      (h.apart (held (by decide))) (h.apart (held (by decide)))
      (separate (by decide) (by decide) (by decide)) (h.apart (held (by decide)))
      (h.apart (held (by decide))) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  exact ⟨next, steps, pc, tls.trans h.tls,
    ⟨rsp.trans h.regs.1, rbp, kept.trans h.regs.2.2⟩, mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
