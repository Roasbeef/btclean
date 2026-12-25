import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalPopCode
import BtcLean.Impl.ISA.RV64.CoreEvalPopped

/-!
  # A call of popstack on RV64

  Checked claims:
  * `Stage.popCall`: popstack removes the top element and returns to the
    body with its registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out back : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow} {u : State}
  {post : State → Prop}

/-- The function popstack. -/
theorem Stage.popCall (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (pc : u.pc = popEntry) (link : u.regs 1 = back) (r10 : u.regs 10 = E.vec)
    (even : back.toNat % 2 = 0) (hold : EvalHold E u.regs)
    (next : ∀ t, t.pc = back → EvalHold E t.regs →
      Stage H S base start E mine k t.mem n old room last out cap rows [] → Served p lib post t) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have write := span_part fixed.ses.write fixed.inside fixed.ses.gap
  obtain ⟨header, ended, few, source, away, -⟩ := h.top fixed
  have seen := fixed.frame.seen fixed.ses h.work
  have differ : (out == nextPlace out rows + 24#64) = false :=
    BEq.comm.trans (end_differs (out := out) (count := rows.length) rfl few).1
  refine h.popped (os := popSlots) (temp := []) (vals := []) (back := back)
    (Q := fun t => t.pc = back) fixed even (by simp) (by simp) (by decide) (by decide) ?_
    (fun t pc hold _ _ stage => next t pc hold stage)
    (fun t pc hold _ _ stage => next t pc hold stage)
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, keep, top, kept, rest⟩ := popBody linked (fixed.frame.room fixed.ses)
    hold.all.1 r10 link even seen read write fixed.vecEven fixed.apart
    (fixed.ses.away.mono fixed.inside) source (place_even h.even rows) away (h.topVec fixed) differ
    h.stack.first ended header.first header.stop
  rw [show popEntry + 0 = popEntry from BitVec.add_zero _] at path
  exact ⟨t, path, keep, top, hold.keep fun j mem => kept j (by
    revert j
    decide), by simp [Regs], rest⟩

end BtcLean.Impl.ISA.RV64.CoreEval
