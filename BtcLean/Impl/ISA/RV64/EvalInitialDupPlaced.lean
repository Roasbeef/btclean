import BtcLean.Impl.ISA.RV64.EvalDupPlaced
import BtcLean.Impl.ISA.RV64.EvalInitialDupFull
import BtcLean.Impl.ISA.RV64.EvalInitialDupExit

/-!
  # The OP_DUP slot and the remaining script

  Checked claims:
  * The mixed stack and unread suffix survive deletion of the temporary.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array buf ptr : Word} {r : Nat → Word} {m : Memory}
open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
variable {live : Word → Prop} {bias fn : Word} {t u : State} {bytes : List UInt8}
open Payload.Sequence (Context Incoming)
open Payload.Initial (Slots)
variable {data stop guard canary : Word}
variable {out saved : Memory} {items : StackItems.Items}
variable {i : Nat} {tail : List UInt8}
open Payload.Sequence (retained retainedCaller)
variable {dest addr : Word} {v : State}

/-- After the temporary is released, the new header array and every
payload are available at the depth check. The cursor, operation
count, script bytes and saved caller have survived both calls. -/
theorem VectorCall.placed
    (ctx : Context p live m r bias fn sp guard canary data stop (0x76 :: tail))
    (h : VectorCall p live (bias + coreRV64EvalScriptBase) sp guard canary stop array buf ptr
      bytes r m t items (data + 1))
    (counted : readLE t.mem (sp + 72) 8 = 1)
    (store : Slots p live u.mem (r 10) (items ++ [(addr, bytes)]) dest (2 * items.length)
      ptr bytes.length)
    (keep : Eval.Copy.Kept live sp (r 10) t.mem u.mem)
    (held : LoopRegs t.regs v.regs)
    (intact : Keeps (retained live sp (items ++ [(addr, bytes)]) dest (2 * items.length))
      u.mem v.mem)
    (image : Text.Mapped (bias + coreRV64EvalScriptBase) coreRV64EvalScript v.mem) :
    let base := bias + coreRV64EvalScriptBase
    Incoming p live v.mem r (items ++ [(addr, bytes)]) dest (2 * items.length) ∧
      v.regs 27 = stop ∧ readLE v.mem (sp + 208) 8 = data + 1 ∧
      readLE v.mem (sp + 72) 8 = 1 ∧ ScriptRange v.mem (data + 1) stop tail ∧
      (∃ saved, ExitFrame p saved v.mem base sp guard canary r) ∧
      Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree v.mem ∧
      DataAccess p.readable (base + 0x2ab478#64) 8 ∧
      Eval.Copy.Kept live sp (r 10) t.mem v.mem := by
  have stay : Eval.Copy.Kept live sp (r 10) t.mem v.mem :=
    fun a k span low away => (intact.read (retainedCaller _ _ _ span low)).trans
      (keep a k span low away)
  obtain ⟨exit, mapped, read⟩ := h.exitReady ctx image stay
  have field := Eval.Copy.slot stay ctx.copy.reserved
  have access := ctx.copy.copy.stackVec
  have header := store.header.after (out := v.mem)
    (fun i hi => intact.read ((retainedCaller _ _ _ access.1 access.2.2.2.2).field i 8 hi))
  refine ⟨⟨store.pos, store.fits, header, ?_, h.inherited.position, h.inherited.marker⟩,
    (held _ (by decide)).trans h.last, (field _ (by decide)).trans h.cursor,
    (field _ (by decide)).trans counted, ?_, exit, mapped, read, stay⟩
  · apply store.afterReads
    intro a k span gap
    have low := gap _ _ ctx.copy.copy.frame
    exact intact.read ⟨span.1, fun j hj => ⟨span.2 j hj, low j hj⟩⟩
  have program : ScriptRange v.mem data stop (0x76 :: tail) := by
    apply ctx.prog.view.after
    intro j hj
    have fits : j + 1 ≤ (0x76 :: tail).length := hj
    have low := ctx.prog.reader.script.1.field j 1 fits
    have span := ctx.env.script.field j 1 fits
    have gap := ctx.away.field j 1 fits
    have same := (stay _ _ span low gap).trans
      ((h.prior _ _ span low (ctx.prog.script.1.field j 1 fits) gap).trans
        (pending_read m (ctx.prog.script.2.field j 1 fits)))
    rw [readByte, readByte] at same
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  exact program.drop (k := 1) (by simp)

end BtcLean.Impl.ISA.RV64.Eval.Dup
