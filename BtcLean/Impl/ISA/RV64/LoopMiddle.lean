import BtcLean.Impl.ISA.LoopLate
import BtcLean.Impl.ISA.RV64.LoopTurned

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
    (m heap : Memory) : Prop where
  /-- The state at the end of the output script. -/
  ready : Ready (j.under 256) w m
  /-- The frame of Step, its code and the engine. -/
  frames : Frames j.p j.H w.a w.g w.I j.pl.vm heap
  /-- The saved words of Step. -/
  keeps : Keeps back j.pl.vm w.a.sp heap
  /-- The frame of the loop. -/
  hold : Holding link j.pl.vm w.a.sp heap
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap
  /-- The index of the redeem script. -/
  index : readLE heap (j.pl.vm + 152) 8 = 2
  /-- The altstack is empty, and no opcode is counted. -/
  zeros : readLE heap (j.pl.vm + 328) 8 = 0 ∧ readLE heap (j.pl.vm + 376) 8 = 0
  /-- The saved stack. -/
  saved : Saved j.p w.I heap j.pl.vm q items

variable {j : Job} {w : Turn} {m heap out : Memory} {link back q : Word} {items : List Item}
  {cost more : Nat} {rs : List (Word × Nat)}

/-- The loop owns the words that change after the output script. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Ready.late_own (h : Ready j w m) :
    ∀ r ∈ lateWords j.pl, GoOwned j.p j.H w.a w.I r.1 r.2 m := by
  intro r mem
  simp only [lateWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have := owned_part (h.holds.still (j.pl.vm + 128, 40) (.head _)) (off := 0) (k := 24)
      (show 0 + 24 ≤ 40 by decide)
    rwa [show (j.pl.vm + 128, 40).1 + word 0 = j.pl.vm + 128 from BitVec.add_zero _] at this
  · exact h.holds.owned _ (List.mem_of_getElem? (i := 1) rfl)
  · exact h.holds.owned _ (List.mem_of_getElem? (i := 5) rfl)

namespace Middle

/-- The facts survive changes of these words. -/
theorem late (h : Middle j w back link q items cost m heap)
    (s : GoSpent j.H w.a.sp (lateWords j.pl) more heap out)
    (keeps : Keeps back j.pl.vm w.a.sp out) (hold : Holding link j.pl.vm w.a.sp out) :
    Middle j w back link q items (cost + more) m out := by
  obtain ⟨index, alt, count, _, saved⟩ := h.ready.late (b := q) (items := items) h.spent s
  exact {
    ready := h.ready
    frames := h.frames.after s fun x mem r one => (h.ready.late_own r one).apart x mem
    keeps := keeps
    hold := hold
    spent := h.spent.trans (late_turn s)
    index := index.trans h.index
    zeros := ⟨alt.trans h.zeros.1, count.trans h.zeros.2⟩
    saved := saved h.saved }

/-- The facts survive a call from Step. -/
theorem called (h : Middle j w back link q items cost m heap)
    (s : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: rs) more heap out)
    (inner : ∀ r ∈ rs, r ∈ lateWords j.pl) :
    Middle j w back link q items (cost + more) m out := by
  have clear : ∀ x, ¬w.a.Off x → Outside rs x := fun x near r mem => by
    by_contra! inside
    obtain ⟨o, lt, rfl⟩ := Hits.offset (r := r) inside
    exact near ((h.ready.late_own r (inner r mem)).off.2 o lt)
  obtain ⟨keeps, hold⟩ := kept_frames h.frames.frame h.frames.area.1 h.frames.area.2 s clear h.keeps
    h.hold
  exact h.late ((spent_up h.frames.frame (by decide) h.frames.area.1 s).wider inner le_rfl) keeps
    hold

end Middle

end BtcLean.Impl.ISA.RV64.Loop
