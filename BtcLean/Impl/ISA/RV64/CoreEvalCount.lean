import BtcLean.Impl.ISA.RV64.CoreEvalTop

/-!
  # The count of the elements after a handler on RV64

  The comparisons and CHECKSIG end at a copy of the code that counts the
  elements. This copy uses the constant that is already in X20.

  Checked claims:
  * `Checking.counted`: this copy also reaches the size check.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {u : State}
  {post : State → Prop}

/-- The code counts the elements and goes to the size check. -/
theorem Checking.counted (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [])
    (site : EvalSite E (evalEntry + 3884) u) (r20 : u.regs 20 = third)
    (next : Checking p H lib post S base start E mine k n (stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have at_ (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE u.mem (E.sp + o) i = w := h.cells _ mem
  have alt := at_ 336#64 8 E.altFirst (by simp [EvalCall.cells])
  have altEnd := at_ 344#64 8 E.altLast (by simp [EvalCall.cells])
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have first := h.stack.first
  have ended := h.stack.last
  have few := le_trans h.stack.fits h.stack.small
  have v8 := field_access readVec fixed.vecEven 8#64 8 (by decide) (by decide)
  have v0 := first_access readVec fixed.vecEven 8 (by decide) (by decide)
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have run : CheckedArrives p ⟨evalEntry + 3884, r, m⟩ fun t => t.mem = m ∧
      EvalSite E (evalEntry + 484) t ∧ t.regs 25 = E.altLast ∧ t.regs 26 = E.altFirst ∧
      t.regs 20 = third ∧ t.regs 12 = word rows.length := by
    refine enterPiece .count 0 linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex room' [r2, r9, r20, first, ended, alt, altEnd,
      X86.Counts.span, elements out (show rows.length ≤ 10000000 by omega)]
    exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl,
      rfl, r20, rfl⟩
  obtain ⟨t, path, rfl, siteT, r25, r26, r20', r12⟩ := run
  exact .code path (next t old room last out cap rows siteT r25 r26 r20' r12 rfl h)

end BtcLean.Impl.ISA.RV64.CoreEval
