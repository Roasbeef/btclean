import BtcLean.Impl.ISA.RV64.EvalInitialAdvance

/-!
  # Growing the main RV64 stack after a null signature

  Checked claims:
  * The linked growth helper appends the key after the null slot.
  * Stack capacity doubles and the cursor branch advances the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withRegion)
open Sequence

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr array : Word} {r : Nat → Word}
  {m heap : Memory} {s t u : State} {cap j : Nat} {token : Script.Token} {op : UInt8}
  {program tail rest : List UInt8} {items : Items}

/-- Appending a nonempty token to a full stack preserves all its
headers, including the first empty slot. -/
theorem Loop.grow
    (setup : Context p live m r bias fn sp guard canary data stop program)
    (h : Loop p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m items
      array items.length buf cap cursor s j)
    (pc : s.pc = bias + coreRV64EvalScriptBase + 400) (ok : s.regs 10 = 1)
    (opcode : readLE s.mem (sp + 204) 4 = word token.opcode.toNat)
    (vec : Output.Holds s.mem (sp + 312) buf (buf + word cap) token.data)
    (fits : token.data.length ≤ cap) (small : items.length < 1000)
    (index : j ≤ items.length)
    (src : Source p live sp stop r m cursor rest)
    (parse : Script.Token.read op tail = some (token, rest))
    (member : token ∈ Script.Token.readAll program)
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (runtime : InsertHeap p (retain live items buf cap) response (bias + coreRV64EvalScriptBase)
      fn array buf items.length items.length token.data.length s) :
    let base := bias + coreRV64EvalScriptBase
    ∃ fresh ptr t,
      Place p (retain live items buf cap) response base fn array fresh buf ptr
        items.length items.length (2 * items.length) token.data.length s t ∧
      t.pc = nextPC base rest ∧ Loop p live base sp guard canary stop r m
        (items ++ [(ptr, token.data)]) fresh (2 * items.length) buf cap cursor t (j + 1) := by
  obtain ⟨site, rs, heap⟩ := s
  dsimp only at pc
  subst site
  have top : rs 2 = sp := h.regs.1.1
  have stack : rs 9 = r 10 := h.regs.1.2.2.2.1
  have version := h.regs.2.1
  have active := h.regs.2.2.2.1
  have ready := h.stack.contents.2.1.withReader h.stack.contents.2.2 h.stack.reader
  have root : Span (withRegion live buf cap) (rs 9) 24 := by
    rw [stack]
    exact setup.copy.copy.stackVec.1.mono (fun _ hx => .inl hx)
  have reader := ready.2.2
  have layout := h.full setup small.le vec fits
  obtain ⟨fresh, ptr, step, path, slots, dataAlloc, _, atCheck, result⟩ :=
    fullPush layout ok version active (by simpa only [top] using opcode) parse pos bound
      (h.fullHeap setup rfl member runtime)
  obtain ⟨u, run, loc, held, flag, _, result⟩ := fullLimit layout path atCheck result
  rw [ite_eq_right small.ne] at loc
  have child : Span (withRegion live buf cap) (rs 2 + -112) 112 := by
    rw [top]
    exact setup.env.child.mono (fun _ hx => .inl hx)
  have added := growEntries result h.stack.contents.1 ready.1 child root pos slots dataAlloc
  have prior := h.stack.pos
  have store := installedSlots (by simp) (by simp; omega)
    (by simpa only [List.length_append, List.length_cons, List.length_nil, stack]
          using result.stack) added reader
  have keep : Eval.Copy.Kept live sp (r 10) heap u.mem := by
    rw [← top, ← stack]
    exact fun _ _ span => result.kept _ _ (retainedSpan span)
  obtain ⟨t, tailRun, site, next⟩ :=
    advanceSlots setup loc (h.regs.held held flag) (index.trans_lt small)
    (h.frame.insertAt setup.copy keep) store
    (by simpa only [top] using result.reader.1)
    ((Eval.Copy.slot keep setup.copy.reserved 208 (by decide)).trans h.cur) src
    (fun image ex span => run.mapped
        (path.mapped (h.images image ex span) ex (retainedSpan span)) ex.2)
  refine ⟨fresh, ptr, t, ⟨step, ?_, run.trans tailRun⟩, site, next⟩
  rw [ite_eq_left rfl]
  exact ⟨rfl, path⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
