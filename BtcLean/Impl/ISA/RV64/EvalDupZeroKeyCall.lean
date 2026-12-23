import BtcLean.Impl.ISA.RV64.EvalDupZeroKeyRequest
import BtcLean.Impl.ISA.RV64.EvalDupZeroKeyTransfer
import BtcLean.Impl.ISA.RV64.EvalDupZeroKeyInvoke

/-!
  # Growing a full two-item stack ending in a null vector

  The original two headers stay live while the interpreter constructs
  its temporary and reloads the top vector to select the copy path.

  Checked claims:
  * The linked helper receives the null vector and both original slots.
  * The script cursor, operation count and caller stay recoverable.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Sequence (Context Incoming protect protectSpan)
open SequencePool (headers)

set_option maxRecDepth 65536

variable {p : Permissions} {sp : Word} {r : Nat → Word} {m : Memory}
  {live : Word → Prop} {bias fn : Word} {s : State}
  {data stop guard canary : Word} {items : StackItems.Items} {tail : List UInt8}

/-- OP_DUP checks both null cursors before calling the growth helper
with the full array and the separate null temporary. -/
theorem Prefix.emptyVectorCall
    (prefixRun : Prefix p m r (bias + coreRV64EvalScriptBase) sp guard canary data stop s)
    (ctx : Context p live m r bias fn sp guard canary data stop (0x76 :: tail))
    (entries : Incoming p live s.mem r items (headers 2) 2)
    (size : items.length = 2) (last : items[1]? = some (0, []))
    (path : CheckedTrace p ⟨bias + coreRV64EvalScriptBase, r, m⟩ s) :
    let base := bias + coreRV64EvalScriptBase
    ∃ t, CheckedTrace p s t ∧
      EmptyVectorCall p live base sp guard canary stop (headers 2) r m t items (data + 1) ∧
      LoopRegs s.regs t.regs ∧ readLE t.mem (sp + 72) 8 = 1 ∧
      Heap.Preserved live (sp + 648) 24 s.mem t.mem := by
  obtain ⟨handler, pc, cursor, balanced, count, _⟩ := prefixRun
  obtain ⟨_, regs, _, _, _, _, _, limit, frame, saved, exit⟩ := handler
  obtain ⟨top, gp, tp, dst, scr, err⟩ := regs
  obtain ⟨index, eq⟩ := List.getElem?_eq_some_iff.mp last
  obtain ⟨contents, _, slots⟩ := entries.contents
  have item := (contents 1 index).1
  rw [eq] at item
  let slot := headers 2 + word (24 * 1)
  change Output.Header s.mem slot 0 0 0 at item
  have head := entries.header
  rw [size, ← dst] at head
  change Output.Header s.mem (s.regs 9) (headers 2) (slot + 24) (slot + 24) at head
  have stack := ctx.copy.copy.stackVec
  rw [← dst] at stack
  have ready := ctx.prog.ready
  have text := path.mapped ready.text ready.exec.2
  have write := ctx.prog.write
  rw [← top] at write
  have aligned : (s.regs 2).toNat % 8 = 0 := by
    rw [top]
    have := ctx.prog.aligned
    omega
  have access : Span p.readable slot 24 := slots.1.2.1.field 24 24 (by decide)
  obtain ⟨v, run, site, held, atSlot, dest, cleared⟩ :=
    requestNull text ready.exec write aligned stack.2.1 stack.2.2.2.1 head.1 head.2.1
      (by decide) access (by decide) item.1 item.2.1
  rw [← pc] at run
  rw [top] at cleared
  have kept : Heap.Preserved (protect live items (headers 2) 2) (sp + 648) 24 s.mem v.mem := by
    rw [cleared]
    exact (Heap.of_framed (StackCopy.clearHeader_frame _ _)).trans
      (Heap.of_framed (prepare_frame _ _ _ _))
  have incoming := incomingAfter ctx.copy entries kept
  have reload := (incoming.contents.1 1 index).1
  rw [eq] at reload
  have header := incoming.header
  rw [size, ← dst] at header
  obtain ⟨t, more, here, link, stackPtr, endPtr, src, held', written⟩ :=
    transferNull (run.mapped text ready.exec.2) ready.exec write aligned stack.2.1
      stack.2.2.2.1 header.2.1 header.2.2 access (by decide) reload.1 reload.2.1
      held atSlot dest
  rw [← site] at more
  rw [top] at src written
  have addr : sp + 648 + 8 = sp + 656 := by rw [BitVec.add_assoc]; rfl
  rw [← addr] at written
  have full : Output.Header t.mem (sp + 648) 0 0 0 := by
    rw [written, cleared]
    exact (prepare_header _ _ _ 0).setFinish _
  have keepAll : Heap.Preserved (protect live items (headers 2) 2) (sp + 648) 24
      s.mem t.mem := by
    intro a j span gap
    rw [written]
    exact ((gap.storeField 8 8 (by decide)).read_store _ _).trans (kept a j span gap)
  have keep : Heap.Preserved live (sp + 648) 24 s.mem t.mem :=
    fun _ _ span => keepAll _ _ (protectSpan span)
  have field := slotRead keep ctx.env.caller
  have trace : CheckedTrace p s t := run.trans more
  refine ⟨t, trace, ⟨here, link, stackPtr.trans dst, by rw [size]; exact endPtr, src,
    ⟨(held' _ (by decide)).trans top, (held' _ (by decide)).trans gp,
      (held' _ (by decide)).trans tp, (held' _ (by decide)).trans dst,
      (held' _ (by decide)).trans scr, (held' _ (by decide)).trans err⟩,
    (held' _ (by decide)).trans limit, (field _ (by decide) (by decide)).trans cursor,
    (field _ (by decide) (by decide)).trans balanced,
    ⟨saved, exitAfter ctx.copy exit (trace.mapped exit.image exit.exec.2) keep⟩,
    by rw [size]; exact incomingAfter ctx.copy entries keepAll, by omega, full, ?_, ?_⟩,
    held', (field _ (by decide) (by decide)).trans count, keep⟩
  · intro a n span low high _
    exact (keep a n span (high.storeField 648 24 (by decide))).trans (frame a n low high)
  intro _ _ image exec _
  exact trace.mapped (path.mapped image exec.2) exec.2

end BtcLean.Impl.ISA.RV64.Eval.Dup
