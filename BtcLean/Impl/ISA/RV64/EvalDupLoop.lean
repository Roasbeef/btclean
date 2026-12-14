import BtcLean.Impl.ISA.RV64.EvalDupPlaced
import BtcLean.Impl.ISA.RV64.EvalLimitNext

/-!
  # RV64 OP_DUP returns to the opcode loop

  The checked limit block uses both stack sizes and the real
  script cursor. A nonempty tail and an original depth below
  1,000 let execution continue.

  Checked claims:
  * The linked code consumes the first opcode and increments the
    position to one, preserving the stack and the unread script.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

open Payload.Sequence (Context Inherited protect protectSpan retain)
open StackItems (withItems withRegion)
variable {data stop guard canary : Word}

variable {heap out saved : Memory} {items : StackItems.Items} {count : Nat}

variable {i : Nat} {tail : List UInt8}

open Payload.Sequence (Store retained retainedCaller)
variable {dest addr : Word} {v : State}

variable {op : UInt8}

/-- With room for a duplicate and another opcode to read, the
interpreter reaches its next iteration with the new stack, one
charged operation and the original unread bytes. -/
theorem Call.loop
    (ctx : Context p live m r bias fn sp guard canary data stop (0x76 :: op :: tail))
    (h : Call p live (bias + coreRV64EvalScriptBase) sp guard canary stop array buf ptr
      bytes r m t items (data + 1))
    (room : items.length < 1000) (index : t.regs 23 = word 0)
    (pc : v.pc = bias + coreRV64EvalScriptBase + 460)
    (counted : readLE t.mem (sp + 72) 8 = 1)
    (store : Store p live u.mem (r 10) (items ++ [(addr, bytes)]) dest (2 * items.length)
      ptr bytes.length)
    (keep : Eval.Copy.Kept live sp (r 10) t.mem u.mem)
    (held : Held t.regs v.regs)
    (intact : Keeps (retained live sp (items ++ [(addr, bytes)]) dest (2 * items.length))
      u.mem v.mem)
    (image : Text.Mapped (bias + coreRV64EvalScriptBase) coreRV64EvalScript v.mem) :
    let base := bias + coreRV64EvalScriptBase
    CheckedArrives p v (fun w =>
      w.pc = base + 372 ∧ w.mem = v.mem ∧ Live r sp w.regs ∧ w.regs 23 = word 1 ∧
      w.regs 27 = stop ∧ readLE w.mem (sp + 208) 8 = data + 1 ∧
      readLE w.mem (sp + 72) 8 = 1 ∧ ScriptRange w.mem (data + 1) stop (op :: tail) ∧
      Inherited p live w.mem r (items ++ [(addr, bytes)]) dest (2 * items.length) ∧
      (∃ saved, ExitFrame p saved w.mem base sp guard canary r) ∧
      Eval.Copy.Kept live sp (r 10) t.mem w.mem ∧
      ∀ j, j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 27] → w.regs j = t.regs j) := by
  obtain ⟨stack, last, cursor, count, unread, ⟨saved, exit⟩, inv, read, stay⟩ :=
    h.placed ctx counted store keep held intact image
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
  have preserved : ∀ j, j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 27] → w.regs j = t.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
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
