import BtcLean.Impl.ISA.RV64.EvalDupZeroKeyLoop
import BtcLean.Impl.ISA.RV64.EvalDupZeroKeyInsert
import BtcLean.Impl.ISA.RV64.EvalInitialDupStep

/-!
  # A linked RV64 OP_DUP step on a null top vector

  Checked claims:
  * The step doubles the two-slot array and appends a null header.
  * The reader resumes with one charged opcode and the unread suffix.
  * The original signature inputs and caller frame remain available.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Sequence (Context Incoming)
open StackItems (withItems)
open SequencePool (headers)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

variable {sp : Word} {r : Nat → Word} {m : Memory} {live : Word → Prop}
  {fn : Word} {s : State} {data stop guard canary : Word}
  {items : StackItems.Items} {tail : List UInt8} {op : UInt8}

/-- The handler checks the old slot, grows the array, skips the
null temporary deletion and reaches the next loop iteration. -/
def EmptyStep (live : Word → Prop) (sp : Word) (items : StackItems.Items)
    (s w : State) : Prop :=
  ∃ t u, CheckedTrace permissions s t ∧
    StackCopy.NullGrowth permissions (withItems live items) respond
      (coreRV64EvalScriptBase + -0x4b752) (sp + -112) (headers 2) (headers 4) 2 t u ∧
    CheckedTrace permissions u w

/-- From a full two-element stack ending in a null item the linked
handler advances one byte and appends a second null item. -/
theorem Prefix.emptyStep
    (prefixRun : Prefix permissions m r coreRV64EvalScriptBase sp guard canary data stop s)
    (ctx : Context permissions live m r 0 fn sp guard canary data stop (0x76 :: op :: tail))
    (entries : Incoming permissions live s.mem r items (headers 2) 2)
    (size : items.length = 2) (last : items[1]? = some (0, []))
    (path : CheckedTrace permissions ⟨coreRV64EvalScriptBase, r, m⟩ s)
    (alloc : ∀ t, StackCopy.GrowRuntime permissions
      (StackCopy.beforeMove (withItems live items) (headers 2) 2)
      respond (coreRV64EvalScriptBase + -0x4b752) (sp + -112) 2 t) :
    ∃ w, EmptyStep live sp items s w ∧
      Waiting coreRV64EvalScriptBase sp (data + 1) stop 1 1 r w ∧
      readLE w.mem (sp + 64) 8 = enabledMask ∧
      ScriptRange w.mem (data + 1) stop (op :: tail) ∧
      Incoming permissions live w.mem r (items ++ [(0, [])]) (headers 4) 4 ∧
      (∃ saved, ExitFrame permissions saved w.mem coreRV64EvalScriptBase sp guard canary r) ∧
      Payload.CopiedReads live r sp m w.mem ∧ Payload.Sequence.Images permissions live m w.mem ∧
      (w.regs 21 = s.regs 21 ∧ SigKept sp s.mem w.mem) := by
  obtain ⟨t, run, call, saved, counted, prior⟩ :=
    Prefix.emptyVectorCall (bias := 0) prefixRun ctx entries size last path
  obtain ⟨u, v, calls, trace, pc, held, store, keep, images⟩ :=
    call.insert ctx (by rw [size]; exact alloc t)
  obtain ⟨_, _, _, _, version, index, active, _⟩ := prefixRun.1
  have prog := ctx.prog.ready
  have image := images prog.text prog.exec ctx.copy.reserved.image
  obtain ⟨w, loop, atLoop, same, regs, advanced, endPtr, cursor, count, suffix,
      stack, exit, stay, fixed⟩ :=
    call.loop (bias := 0) ctx (by omega)
      ((saved 23 (by decide)).trans index) pc counted store keep held image
  have ver := (fixed 22 (by decide)).trans ((saved 22 (by decide)).trans version)
  have flag := (fixed 24 (by decide)).trans ((saved 24 (by decide)).trans active)
  have field (off : Word) (small : off.toNat + 8 ≤ 648) :
      readLE w.mem (sp + off) 8 = readLE s.mem (sp + off) 8 :=
    (Eval.Copy.slot stay ctx.copy.reserved off (by omega)).trans
      (slotRead prior ctx.env.caller off (by omega) (.inl small))
  have args : w.regs 21 = s.regs 21 ∧ SigKept sp s.mem w.mem :=
    ⟨(fixed 21 (by decide)).trans (saved 21 (by decide)), field 48 (by decide),
      field 56 (by decide), field 80 (by decide), field 88 (by decide)⟩
  obtain ⟨_, _, _, depth, _, minimal, mask, ⟨a, b, c⟩, ⟨start, finish, limit⟩⟩ := prefixRun
  obtain ⟨origin, frame⟩ := exit
  refine ⟨w, ⟨t, u, run, ?_, trace.trans loop⟩,
    ⟨atLoop, regs, ver, advanced, flag, endPtr,
      ⟨(field _ (by decide)).trans a, (field _ (by decide)).trans b, (field _ (by decide)).trans c⟩,
      (field _ (by decide)).trans depth, count, (field _ (by decide)).trans minimal, cursor,
      ⟨(field _ (by decide)).trans start, ?_, ?_⟩, frame.alt, frame.last⟩,
    (field _ (by decide)).trans mask, suffix, ?_, ⟨origin, frame⟩, ?_, ?_, args⟩
  · rw [size] at calls
    exact calls
  · rw [BitVec.add_assoc] at finish ⊢
    exact (field _ (by decide)).trans finish
  · rw [BitVec.add_assoc] at limit ⊢
    exact (field _ (by decide)).trans limit
  · rw [size] at stack
    exact stack
  · intro a k span low high away
    exact (stay a k span low away).trans (call.prior a k span low high away)
  rw [same]
  exact images

end BtcLean.Impl.ISA.RV64.Eval.Dup
