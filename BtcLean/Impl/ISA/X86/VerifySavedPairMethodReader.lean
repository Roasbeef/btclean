import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDepth
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReader

/-!
  # Closing the original flagged interpreter's reader

  Successful interpreter execution reports zero and drops the
  twenty-byte reader. The call retains the whole P2SH allocation
  as well as the active four-slot array.

  Checked claims:
  * The checked final increment and balanced branch report zero.
  * Reader cleanup retains the optional saved pair and null item.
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
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {origin target result signed checked call builder fin back : State}

open Eval.InlineInsert
variable {ip prev invoke : State}

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}

variable {next earlier loop : State}

/-- The final increment and report lead to the real deletion
of all twenty bytes reserved for the empty script reader. -/
theorem FalseItem.freeReader
    (h : FalseItem flags hash signature key ptr address array origin target u next)
    (size : hash.length = 20) :
    ∃ back, Eval.Payload.ViaDelete permissions (withRegion reserved array 96) respond
        coreAMD64EvalScriptBase sp (reader 20) 20 next back ∧
      back.pc = coreAMD64EvalScriptBase + 1438 ∧ back.fsBase = 0x6000 ∧
      back.regs 4 = sp ∧ back.regs 5 = sp + 1840 ∧ back.regs 14 = 1 ∧
      Core.Heap.Preserved (withRegion reserved array 96) (sp - 8) 8
        (Eval.reportSuccess (Eval.increment next.mem sp) (registers 9)) back.mem := by
  obtain ⟨image, del⟩ := h.source.inputCode size
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have access : UserSpan permissions.readable sp 1848 := readable (by decide)
  have ctl := h.control
  have run := Eval.reportBalanced (f := next.flags) (fs := 0x6000) image ex access
    (writable (by decide) (by decide)) ctl.fields.status ctl.one ctl.buffer.1
    ctl.fields.alt.1 ctl.fields.alt.2
    (fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩)
    h.regs.1 h.regs.2.1 (ctl.iter.trans ctl.fields.last.symm) ctl.balanced
  have start : (⟨coreAMD64EvalScriptBase + 723, next.regs, next.flags,
      next.mem, 0x6000⟩ : State) = next := by rw [← h.pc, ← h.tls]
  rw [start] at run
  obtain ⟨_, t, path, cleanup⟩ := run
  have cap := ctl.buffer.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at cap
  have limit : readLE (Eval.reportSuccess (Eval.increment next.mem sp) (registers 9))
      (sp + 304#64) 8 = reader 20 + word 20 :=
    (Eval.final_read (separate (by decide) (by decide) (by decide))
      (fun _ => separate (by decide) (by decide) (by decide))).trans cap
  exact Eval.Payload.release (low := low) image ex del
    (executable (by decide) (by decide +kernel)) access rfl (by decide)
    (readable (by decide)) (writable (by decide) (by decide))
    path cleanup (by decide) limit (readerRelease _ _)

/-- The reader release leaves the original guard, saved caller
frames and main item available for interpreter success. -/
structure ReaderDropped (flags : Script.Flags) (hash signature key : List UInt8)
    (array : Word) (origin next back : State) : Prop where
  /-- The checked request used the full retained allocation. -/
  via : Eval.Payload.ViaDelete permissions (withRegion reserved array 96) respond
    coreAMD64EvalScriptBase sp (reader 20) 20 next back
  /-- The guard and register reloads are next. -/
  pc : back.pc = coreAMD64EvalScriptBase + 1438
  /-- The original segment and frame registers are intact. -/
  regs : back.fsBase = 0x6000 ∧ back.regs 4 = sp ∧ back.regs 5 = sp + 1840 ∧ back.regs 14 = 1
  /-- The retained array contains the null item. -/
  head : Core.Output.Header back.mem (sp + 1984#64) array (array + 24) (array + 96#64)
  /-- The top has no backing allocation or bytes. -/
  item : Core.Output.Header back.mem array 0 0 0
  /-- The original saved registers and return links survive. -/
  caller : Original flags signature key origin back.mem
  /-- The locking program and loader images survive. -/
  source : Source hash back.mem
  /-- The interpreter reports a successful execution. -/
  ok : (readLE back.mem (registers 9) 4).truncate 32 = 0

/-- The reader release is separate from the retained main array.
The only writes to the protected state are the opcode position,
success status and release link. -/
theorem FalseItem.released
    (h : FalseItem flags hash signature key ptr address array origin target u next)
    (size : hash.length = 20) :
    ∃ back, ReaderDropped flags hash signature key array origin next back := by
  obtain ⟨back, via, loc, tls, top, bp, yes, keep⟩ := h.freeReader size
  obtain ⟨_, _, old, _⟩ := h.via
  have slots := old.start.resources.2.2.2
  have same (a k) (span : Span (withRegion reserved array 96) a k)
      (link : DisjointRead (sp - 8) 8 a k) (pos : DisjointRead (sp + 108#64) 4 a k)
      (status : DisjointRead (registers 9) 4 a k) :
      readLE back.mem a k = readLE next.mem a k :=
    (keep _ _ span link).trans (Eval.final_read pos (fun _ => status))
  refine ⟨back, via, loc, ⟨tls, top, bp, yes⟩, h.head.after ?_, h.item.after ?_,
    h.caller.after ?_, h.source.after ?_, ?_⟩
  · intro i hi
    apply same
    · exact ((held (a := sp + 1984#64) (n := 24) (by decide)).field i 8 hi).mono
        fun _ x => .inl (.inl x)
    all_goals exact (show DisjointRead _ _ (sp + 1984#64) 24 from
        separate (by decide) (by decide) (by decide)).field i 8 hi
  · intro i hi
    have fit := hi.trans (by decide : 24 ≤ 96)
    exact same _ _ ((Core.StackItems.regionSpan reserved slots.2.1.1).field i 8 fit)
      ((slots.apart (held (by decide))).flip.field i 8 fit)
      ((slots.apart (held (by decide))).flip.field i 8 fit)
      ((slots.apart (held (by decide))).flip.field i 8 fit)
  · intro a k safe
    exact same _ _ (safe.1.mono fun _ x => .inl x) (safe.2.1.storeField 4096 8 (by decide))
      (safe.2.2.2.1.storeField 0 4 (by decide)) safe.2.2.2.2.2
  · intro a k ext
    exact same _ _ (ext.1.1.mono fun _ x => .inl (.inl x)) (ext.2.storeField 4096 8 (by decide))
      (ext.1.2.2.1.storeField 108 4 (by decide)) (ext.1.2.2.2 (by decide))
  rw [keep _ _ ((held (by decide)).mono fun _ x => .inl (.inl x))
    (separate (by decide) (by decide) (by decide)), Eval.reportSuccess, ite_eq_right (by decide)]
  rw [Btcd.RiscV.readLE_store32]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
