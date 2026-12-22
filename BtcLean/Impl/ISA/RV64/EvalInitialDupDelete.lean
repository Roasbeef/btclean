import BtcLean.Impl.ISA.RV64.EvalDupDelete
import BtcLean.Impl.ISA.RV64.EvalInitialDupGrown

/-!
  # Freeing the OP_DUP temporary with a null item below the top

  Checked claims:
  * The delete response preserves the caller and the grown stack.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp slot buf ptr : Word} {r regs : Nat → Word} {m : Memory}
open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
variable {live : Word → Prop} {response : State → Option State} {bias fn : Word}
  {t u : State} {bytes : List UInt8}
open Payload.Sequence (Context retain)
variable {data stop guard canary : Word}
open Payload.Sequence (retainedSpan)
variable {dest addr : Word}
open Payload.Sequence (retained retainedCaller)
variable {v : State}
variable {items : StackItems.Items} {program : List UInt8} {next : Word}

/-- The handler frees its temporary at the actual return from the
growth helper. All occupied slots survive the external response. -/
theorem VectorCall.discard
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (h : VectorCall p live (bias + coreRV64EvalScriptBase) sp guard canary stop slot buf ptr
      bytes r m t items next)
    (calls : Payload.Full.Calls p (retain live items ptr bytes.length) response
      (bias + coreRV64EvalScriptBase) fn sp slot dest ptr addr items.length bytes.length t u)
    (grown : StackCopy.Grown (retain live items ptr bytes.length)
      t.regs (sp + -112) slot dest addr items.length t.mem bytes u)
    (head : Output.Header u.mem (sp + 648) ptr (ptr + word bytes.length) (ptr + word bytes.length))
    (runtime : Releases p (retained live sp (items ++ [(addr, bytes)]) dest (2 * items.length))
      response (bias + coreRV64EvalScriptBase) sp ptr bytes.length u) :
    let base := bias + coreRV64EvalScriptBase
    let active := retained live sp (items ++ [(addr, bytes)]) dest (2 * items.length)
    ∃ back v, ViaDelete p active response base sp ptr bytes.length u back ∧
      CheckedTrace p back v ∧ v.pc = base + 460 ∧ LoopRegs t.regs v.regs ∧
      Keeps active u.mem v.mem ∧ Text.Mapped base coreRV64EvalScript v.mem := by
  let base := bias + coreRV64EvalScriptBase
  have prog := ctx.prog.ready
  have exec := prog.exec
  have image := calls.mapped (h.images prog.text exec ctx.copy.reserved.image) exec
    (retainedSpan ctx.copy.reserved.image)
  have del := ctx.env.release
  rw [Payload.deleteAt] at del
  have mapped := calls.mapped (h.images del.2.1 del.2.2 del.1) del.2.2 (retainedSpan del.1)
  have held : LoopRegs t.regs u.regs := by
    intro j hj
    obtain ⟨_, top, gp, tp, _, stack, obj, err, _, st, ver, index, flag, _, _, stop⟩ := grown.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  have stack := h.regs.1
  rw [← stack] at head
  obtain ⟨call, trace, pc, link, arg, size, saved, same⟩ :=
    release image exec (stack.symm ▸ ctx.prog.access) (stack.symm ▸ ctx.prog.aligned)
      held head h.fresh.1.1
  have loc : u.pc = base + 4752 := grown.1.trans h.link
  have fromU : CheckedTrace p u call := by rw [← loc] at trace; exact trace
  have request : Request p base sp ptr bytes.length u call :=
    ⟨fromU, pc, by rw [pc, same]; exact mapped, by rw [pc]; exact del.2.2,
      link, (saved _ (by decide)).trans stack, Payload.callerAligned ctx.env.aligned,
      arg, h.fresh.1.1, size⟩
  obtain ⟨back, responseEq, resumed⟩ := runtime _ request
  have keep := resumed.2.2
  rw [same] at keep
  have code := retainedCaller (items ++ [(addr, bytes)]) dest (2 * items.length)
    ctx.copy.reserved.image
    (writableApart ctx.copy.copy.write exec.2)
  have loaded := keep.mapped code image
  obtain ⟨v, jump, target, regs, eq⟩ := resume loaded exec (saved.resume resumed)
  have locBack := resumed.1.trans link
  rw [← locBack] at jump
  exact ⟨back, v, ⟨call, request, responseEq, resumed⟩, jump, target, regs,
    eq.symm ▸ keep, eq.symm ▸ loaded⟩

end BtcLean.Impl.ISA.RV64.Eval.Dup
