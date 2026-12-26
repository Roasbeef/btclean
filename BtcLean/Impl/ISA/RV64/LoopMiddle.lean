import BtcLean.Impl.ISA.RV64.LoopPassing

/-!
  # Step after the output script of a P2SH input on RV64

  After the output script of a P2SH input Step calls four functions before it
  goes on with the redeem script.

  Checked claims:
  * A call that changes only the main stack and the header of the list of scripts
    keeps all that Step needs later.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Step works on a P2SH input after the output script. The memory `m` is the one
at the end of that script, and `heap` is the present one. The engine holds a copy
of the stack that the input script left, with the rows at `q`. -/
structure Middle (j : Job) (w : Turn) (back link q : Word) (items : List Item) (cost : Nat)
    (m heap : Memory) : Prop extends Passing j w back link 2 (turnWords j.pl) cost m heap where
  /-- The saved stack. -/
  saved : Saved j.p w.I heap j.pl.vm q items

variable {j : Job} {w : Turn} {m heap out : Memory} {link back q : Word} {items : List Item}
  {cost more : Nat} {rs : List (Word × Nat)}

namespace Middle

/-- The facts survive changes of these words. -/
theorem late (h : Middle j w back link q items cost m heap)
    (s : GoSpent j.H w.a.sp (lateWords j.pl) more heap out)
    (keeps : Keeps back j.pl.vm w.a.sp out) (hold : Holding link j.pl.vm w.a.sp out) :
    Middle j w back link q items (cost + more) m out :=
  { h.toPassing.late .none s keeps hold with
    spent := h.spent.trans (late_turn s)
    saved := h.ready.late (j := j.under 256) h.spent s h.saved }

/-- The facts survive a call from Step. -/
theorem called (h : Middle j w back link q items cost m heap)
    (s : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: rs) more heap out)
    (inner : ∀ r ∈ rs, r ∈ lateWords j.pl) :
    Middle j w back link q items (cost + more) m out := by
  have done := h.toPassing.called .none s inner
  exact h.late ((spent_up h.frames.frame (by decide) h.frames.area.1 s).wider inner le_rfl)
    done.keeps done.hold

end Middle

end BtcLean.Impl.ISA.RV64.Loop
