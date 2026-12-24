import BtcLean.Impl.ISA.X86.VerifySavedPairMethodEmpty
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerSlot

/-!
  # Publishing the false Script item for a malformed key

  The result byte at +178 determines the empty vector. The
  original physical array remains live. Its first slot is
  separate from the verifier's complete saved stack.

  Checked claims:
  * The checked result publication reaches the stack limit test.
  * The new sole item has three zero header words.
  * Caller saves, the backup and all other frame reads survive.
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

/-- The available first slot is separate from every caller read. -/
theorem EmptyPair.apart
    (h : EmptyPair flags hash signature key ptr address array origin target u done t)
    {a : Word} {k : Nat} (span : Span live a k) :
    DisjointRead array 24 a k := by
  simpa using (h.start.stack.apart span).flip.storeField 0 24 (by decide)

/-- The checked path reloads the false byte and empties the first slot.
The ordinary CHECKSIG opcode joins the stack limit test. -/
theorem EmptyPair.push
    (h : EmptyPair flags hash signature key ptr address array origin target u done t)
    (size : hash.length = 20) :
    ∃ next, CheckedTrace permissions t next ∧ next.pc = coreAMD64EvalScriptBase + 638 ∧
      next.fsBase = 0x6000 ∧ Eval.Live sp (registers 6) next.regs ∧
      next.mem = falseMemory t.mem array := by
  obtain ⟨_, _, two⟩ := h.via
  have src := h.start.source.after h.reads.1
  have image := (src.inputCode size).1
  have empty := (src.globals size).1.2.1
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have head := (h.reads.2 160 8 (by decide)).trans h.start.main
  have bit := (h.reads.2 178 1 (by decide)).trans h.start.result.2
  have op := (h.reads.2 180 4 (by decide)).trans h.start.opcode
  have space : UserSpan permissions.writable array 24 := by
    simpa [UserSpan] using h.start.stack.storage.2.2.2.1.field 0 24 (by decide)
  obtain ⟨_, w, trace, loc, seg, top, bp, script, dst, source, zero, len, cleared⟩ :=
    startFalse image two.pc ex two.regs.2.1 two.stack head h.head (by simp) bit empty
      (readable (by decide)) (readable (by decide)) (readable (by decide)) space
  obtain ⟨_, next, steps, pc, tls, rsp, rbp, kept, mem⟩ :=
    endFalse (Eval.preserve trace image ex) loc ex bp dst source zero len cleared head h.head op
      empty (readable (by decide)) (readable (by decide)) (readable (by decide)) space
      (writable (by decide) (by decide)) (h.apart (held (by decide))) (h.apart (held (by decide)))
      (separate (by decide) (by decide) (by decide)) (h.apart (held (by decide)))
  exact ⟨next, trace.trans steps, pc, tls.trans (seg.trans two.tls),
    ⟨rsp.trans (top.trans two.regs.1), rbp, kept.trans (script.trans two.regs.2.2)⟩, mem⟩

/-- The actual array is also separate from the P2SH allocation
reserved before the signature handler ran. -/
theorem EmptyPair.separateSlot
    (h : EmptyPair flags hash signature key ptr address array origin target u done t)
    {a : Word} {n : Nat} (span : Span reserved a n) :
    DisjointRead array 24 a n := by
  obtain ⟨_, _, _, _, _, inv, _, _⟩ := h.start.preserved
  rw [h.start.slots]
  simpa using (inv.start.stack.apart span).flip.storeField 0 24 (by decide)

/-- Publishing a zero allocation and null item advances the main
end by one slot while preserving the four-slot capacity. -/
theorem EmptyPair.falseSlot
    (h : EmptyPair flags hash signature key ptr address array origin target u done t) :
    Core.Output.Header (falseMemory t.mem array) (sp + 1984#64) array
      (array + 24) (array + 96#64) ∧
    Core.Output.Header (falseMemory t.mem array) array 0 0 0 := by
  have gap : DisjointRead array 24 (sp + 1984#64) 24 := h.apart (held (by decide))
  have item := Eval.Payload.spareInitial (StackCopy.cleared t.mem array) array 0 0
  constructor
  · apply Core.Output.Header.setFinish
    apply h.head.after
    intro i hi
    erw [(gap.storeField 8 8 (by decide) |>.field i 8 hi).read_store]
    exact initializedFrame _ _ _ _ (gap.field i 8 hi)
  apply (item.setFinish 0).after
  exact fun i hi => ((gap.flip.storeField 8 8 (by decide)).field i 8 hi).read_store _ _

/-- The original verifier, saved pair and caller registers survive
publication of the null result. -/
theorem EmptyPair.callerAfter
    (h : EmptyPair flags hash signature key ptr address array origin target u done t) :
    Original flags signature key origin (falseMemory t.mem array) :=
  h.caller.after fun _ _ safe =>
    falseRead _ (h.separateSlot safe.1) (safe.2.2.2.2.1.storeField 8 8 (by decide))

/-- The loop state and external reads retain their values from
the moment the signature helper returned. -/
theorem EmptyPair.readAfter
    (h : EmptyPair flags hash signature key ptr address array origin target u done t) :
    ComparedReads done.mem (falseMemory t.mem array) := by
  refine ⟨fun _ _ safe => (falseRead _ (h.apart safe.1.1)
    (safe.1.2.2.1.storeField 1992 8 (by decide))).trans (h.reads.1 _ _ safe), ?_⟩
  intro off k fit
  have main : DisjointRead (sp + 1984#64 + 8) 8 sp 1856 :=
    separate (by decide) (by decide) (by decide)
  have span : Span live sp 1856 := held (by decide)
  refine Eq.trans ?_ (h.reads.2 _ _ fit)
  simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    falseRead t.mem (h.apart (span.field off.toNat k fit)) (main.field off.toNat k fit)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
