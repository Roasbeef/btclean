import BtcLean.Impl.ISA.RV64.CoreEvalCount
import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalPopCode
import BtcLean.Impl.ISA.RV64.CoreEvalPopped

/-!
  # The removal of a true answer on RV64

  Checked claims:
  * `verifyPop`: EQUALVERIFY and CHECKSIGVERIFY remove their answer and reach
    the size check.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow} {u : State}
  {post : State → Prop} {r : Nat → Word}

/-- The call to popstack. -/
private theorem verifyCall (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 6436, r, m⟩ fun t => t.mem = m ∧ t.pc = popEntry + 0 ∧
      t.regs 1 = evalEntry + 6442 ∧ t.regs 10 = E.vec ∧ ∀ j ∈ 2 :: saved, t.regs j = r j := by
  have r9 := hold.all.2.2.2.1
  refine enterPiece .compare 274 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r9]
  exact ⟨_, .refl, rfl, by dsimp only; decide, rfl, rfl, by simp [saved, put_apply]⟩

/-- After it the elements are counted. -/
private theorem verifyBack (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 6442, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      t.regs 20 = r 20 ∧ t.pc = evalEntry + 3884 := by
  refine enterPiece .compare 280 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), rfl, by dsimp only; decide⟩

/-- EQUALVERIFY and CHECKSIGVERIFY remove a true answer. -/
theorem verifyPop (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (site : EvalSite E (evalEntry + 6436) u) (r20 : u.regs 20 = third)
    (next : Checking p H lib post S base start E mine k n (stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have writeVec := span_part fixed.ses.write fixed.inside fixed.ses.gap
  obtain ⟨header, ended, few, source, away, -⟩ := h.top fixed
  have seen := fixed.frame.seen fixed.ses h.work
  have differ : (out == nextPlace out rows + 24#64) = false :=
    BEq.comm.trans (end_differs (out := out) (count := rows.length) rfl few).1
  have back (t : State) (pc : t.pc = evalEntry + 6442) (hold : EvalHold E t.regs)
      (regs : Regs [(20, third)] t.regs)
      (stage : Stage H S base start E mine k t.mem n old room last out cap rows []) :
      Served p lib post t := by
    obtain ⟨v, path, same, holdV, r20, pcV⟩ :=
      verifyBack (r := t.regs) (fixed.linked.work fixed.ses stage.work) hold
    rw [← pc] at path
    exact .code path (Checking.counted fixed (same.symm ▸ stage) ⟨pcV, holdV⟩
      (r20.trans (regs _ (List.mem_singleton_self _))) next)
  refine h.popped (os := popSlots) (temp := []) (vals := [(20, third)])
    (back := evalEntry + 6442) (Q := fun t => t.pc = evalEntry + 6442) fixed (by decide)
    (by simp [saved]) (by simp) (by decide) (by decide) ?_ ?_ ?_
  · obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    refine runThen (verifyCall linked hold) ?_
    rintro ⟨pc, g, heap⟩ ⟨rfl, rfl, link, r10, same⟩
    dsimp only at link r10 same
    refine runThen (popBody linked room' ((same 2 (by simp)).trans hold.all.1) r10 link (by decide)
      seen readVec writeVec fixed.vecEven fixed.apart (fixed.ses.away.mono fixed.inside) source
      (place_even h.even rows) away (h.topVec fixed) differ h.stack.first ended header.first
      header.stop) ?_
    rintro t ⟨keep, top, kept, rest⟩
    have both (j : Nat) (mem : j ∈ 2 :: saved) : t.regs j = r j := (kept j mem).trans (same j mem)
    exact ⟨t, .refl, keep, top, hold.keep fun j mem => both j (by
      revert j
      decide), List.forall_mem_singleton.mpr ((both 20 (by simp [saved])).trans r20), rest⟩
  · exact fun t pc hold regs _ stage => back t pc hold regs stage
  · exact fun t pc hold regs _ stage => back t pc hold regs stage

end BtcLean.Impl.ISA.RV64.CoreEval
