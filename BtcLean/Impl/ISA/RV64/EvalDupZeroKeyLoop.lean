import BtcLean.Impl.ISA.RV64.EvalDupLoop
import BtcLean.Impl.ISA.RV64.EvalDupZeroKeyExit

/-!
  # Continuing after the empty OP_DUP copy

  Checked claims:
  * The next token begins after OP_DUP and the new item is on top.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array buf ptr : Word} {r : Nat → Word} {m : Memory}
  {n : Nat}
open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
variable {live : Word → Prop} {bias fn : Word} {t u : State} {bytes : List UInt8}
open Payload.Sequence (Context Incoming)
open Payload.Initial (Slots)
variable {data stop guard canary : Word}
variable {saved : Memory} {items : StackItems.Items} {count : Nat}
variable {tail : List UInt8}
open Payload.Sequence (retained)
variable {dest addr : Word} {v : State}
variable {op : UInt8}

/-- With room for a duplicate and another opcode to read, the
interpreter reaches its next iteration with the new stack, one
charged operation and the original unread bytes. -/
theorem EmptyVectorCall.loop
    (ctx : Context p live m r bias fn sp guard canary data stop (0x76 :: op :: tail))
    (h : EmptyVectorCall p live (bias + coreRV64EvalScriptBase) sp guard canary stop array
      r m t items (data + 1))
    (room : items.length < 1000) (index : t.regs 23 = word 0)
    (pc : v.pc = bias + coreRV64EvalScriptBase + 460)
    (counted : readLE t.mem (sp + 72) 8 = 1)
    (stack : Incoming p live v.mem r (items ++ [(0, [])]) dest (2 * items.length))
    (stay : Eval.Copy.Kept live sp (r 10) t.mem v.mem)
    (held : LoopRegs t.regs v.regs)
    (image : Text.Mapped (bias + coreRV64EvalScriptBase) coreRV64EvalScript v.mem) :
    let base := bias + coreRV64EvalScriptBase
    CheckedArrives p v (fun w =>
      w.pc = base + 372 ∧ w.mem = v.mem ∧ Live r sp w.regs ∧ w.regs 23 = word 1 ∧
      w.regs 27 = stop ∧ readLE w.mem (sp + 208) 8 = data + 1 ∧
      readLE w.mem (sp + 72) 8 = 1 ∧ ScriptRange w.mem (data + 1) stop (op :: tail) ∧
      Incoming p live w.mem r (items ++ [(0, [])]) dest (2 * items.length) ∧
      (∃ saved, ExitFrame p saved w.mem base sp guard canary r) ∧
      Eval.Copy.Kept live sp (r 10) t.mem w.mem ∧
      ∀ j, j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 24, 27] → w.regs j = t.regs j) := by
  obtain ⟨⟨saved, exit⟩, inv, read⟩ := h.exitReady ctx image stay
  have field := Eval.Copy.slot stay ctx.copy.reserved
  have last := (held 27 (by decide)).trans h.last
  have cursor := (field 208 (by decide)).trans h.cursor
  have count := (field 72 (by decide)).trans counted
  have program : ScriptRange v.mem data stop (0x76 :: op :: tail) := by
    apply ctx.prog.view.after
    intro j hj
    have fits : j + 1 ≤ (0x76 :: op :: tail).length := hj
    have low := ctx.prog.reader.script.1.field j 1 fits
    have span := ctx.env.script.field j 1 fits
    have gap := ctx.away.field j 1 fits
    have same := (stay _ _ span low gap).trans
      ((h.prior _ _ span low (ctx.prog.script.1.field j 1 fits) gap).trans
        (pending_read m (ctx.prog.script.2.field j 1 fits)))
    rw [readByte, readByte] at same
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  have unread : ScriptRange v.mem (data + 1) stop (op :: tail) :=
    program.drop (k := 1) (by simp)
  let base := bias + coreRV64EvalScriptBase
  have loc : base + 460 + 0x2ab2ac#64 = base + 0x2ab478#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [← loc] at inv read
  have top := (held 2 (by decide)).trans h.regs.1
  have dst := (held 9 (by decide)).trans h.regs.2.2.2.1
  have access := ctx.copy.copy.stackVec
  obtain ⟨window, ex⟩ :=
    executableWindow exit.image exit.exec limitCode_eq (by decide) (by decide) (by decide +kernel)
  obtain ⟨w, trace, atLoop, same, advanced, fixed⟩ :=
    continueLoop (r := v.regs) (a := dest) (b := 0) (n := items.length + 1) (k := 0) (pos := 0)
      window (top.symm ▸ exit.access) (top.symm ▸ exit.aligned)
      (by rw [dst]; exact access.2.1) (by rw [dst]; exact access.2.2.2.1) inv read
      (by rw [dst]; exact stack.header.1)
      (by rw [dst]; simpa only [List.length_append, List.length_cons, List.length_nil]
        using stack.header.2.1)
      (by rw [top]; exact exit.alt) (by rw [top]; exact exit.last)
      (by omega) (by rw [top, cursor, last]; exact unread.live)
      ((held 23 (by decide)).trans index) (by decide) ex
  change v.pc = bias + coreRV64EvalScriptBase + 460#64 at pc
  rw [← pc] at trace
  rw [BitVec.add_assoc] at atLoop
  have preserved : ∀ j, j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 24, 27] → w.regs j = t.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      exact (fixed _ (by decide)).trans (held _ (by decide))
  obtain ⟨spEq, gp, tp, stackEq, scr, err⟩ := h.regs
  refine ⟨w, trace, atLoop, same, ⟨(preserved _ (by decide)).trans spEq,
    (preserved _ (by decide)).trans gp, (preserved _ (by decide)).trans tp,
    (preserved _ (by decide)).trans stackEq, (preserved _ (by decide)).trans scr,
    (preserved _ (by decide)).trans err⟩, advanced, (fixed _ (by decide)).trans last,
    ?_, ?_, ?_, ?_, ?_, ?_, preserved⟩
  all_goals rw [same]
  · exact cursor
  · exact count
  · exact unread
  · exact stack
  · exact ⟨saved, exit⟩
  exact stay

end BtcLean.Impl.ISA.RV64.Eval.Dup
