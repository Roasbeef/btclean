import BtcLean.Impl.ISA.RV64.LoopFreedKept
import BtcLean.Impl.ISA.RV64.LoopRefused
import BtcLean.Impl.ISA.RV64.LoopWitnessCode

/-!
  # verifyWitnessProgram has changed the header of the main stack on RV64

  Checked claims:
  * `Freed.crosses`: Step keeps its frame, its code and its other inputs over such a call.
  * `Freed.breaks`: if the call returned an error, then the loop returns this error.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {r : Nat → Word}
  {link back : Word} {S : Scripts} {n cost price : Nat} {ex : List (Word × Nat)}

/-- The words that the call may change if it takes another table for the main stack. -/
def crossWords (pl : Place) : List (Word × Nat) :=
  (pl.vm + 288, 24) :: (pl.vm + 424, 8) :: lateWords pl

/-- They are words of a run of the loop. -/
theorem cross_stretch {q : Word × Nat} (mem : q ∈ crossWords j.pl) :
    q ∈ (j.pl.vm + 288, 24) :: stretchWords j w ∨ q = (j.pl.vm + 128, 24) := by
  simp only [crossWords, lateWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    simp [stretchWords, stillWords, cells, openWords]

/-- Step keeps its frame, its code and its other inputs over the call. -/
theorem Freed.crosses (F : Freed j w)
    (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (s : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: ex) price heap out)
    (inner : ∀ q ∈ ex, q ∈ crossWords j.pl) :
    GoSpent j.H w.a.sp ((j.pl.vm + 288, 24) :: stretchWords j w) (cost + price) m out ∧
      (∀ x, headless j.pl.vm w.I x → out x = m x) ∧
      GoFrame j.p j.H w.a w.g (headless j.pl.vm w.I) out out ∧
      j.extra (headless j.pl.vm w.I) out ∧ Keeps back j.pl.vm w.a.sp out ∧
      Holding link j.pl.vm w.a.sp out := by
  have old : Primed (j.under 256) w m := h.ready.toPrimed
  have R : Primed j w m :=
    { old with area := ⟨le_trans (Nat.le_add_right _ _) old.area.1, old.area.2⟩ }
  have total : GoSpent j.H w.a.sp ((j.pl.vm + 288, 24) :: stretchWords j w) (cost + price) m out :=
    (h.spent.wider (fun q mem => .tail _ (turn_stretch mem)) le_rfl).trans
      ((spent_up h.frames.frame (by decide) h.frames.area.1 s).mono fun q mem => by
        rcases cross_stretch (w := w) (inner q mem) with mem | rfl
        · exact ⟨q, mem, 0, (BitVec.add_zero _).symm, by omega⟩
        · exact ⟨(j.pl.vm + 128, 40), by simp [stretchWords, stillWords], 0,
            (BitVec.add_zero _).symm, show 0 + 24 ≤ 40 by decide⟩)
  obtain ⟨same, frame, extra⟩ := F.stretch R total
  have off : ∀ q ∈ crossWords j.pl, Span w.a.Off q.1 q.2 := fun q mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact R.header_owned.off
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (R.holds.still _ (by simp [stillWords])).off
    · exact (h.ready.late_own q mem).off
  have clear : ∀ x, ¬w.a.Off x → Outside ex x := fun x near q mem => by
    by_contra! inside
    obtain ⟨o, lt, rfl⟩ := Hits.offset (r := q) inside
    exact near ((off q (inner q mem)).2 o lt)
  obtain ⟨keeps, hold⟩ := kept_frames h.frames.frame h.frames.area.1 h.frames.area.2 s clear
    h.keeps h.hold
  exact ⟨total, same, frame, extra, keeps, hold⟩

/-- After an error of the call the loop returns this error. -/
theorem Freed.breaks (F : Freed j w)
    (h : Passing j w (btcdRV64ExecuteLoopBase + word 40) link n (turnWords j.pl) cost m heap)
    (N : EndNeeds j lib S)
    (s : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: ex) price heap out)
    (inner : ∀ q ∈ ex, q ∈ crossWords j.pl) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (bad : r 10 ≠ 0) :
    Served j.p lib (Over j w link ((j.pl.vm + 288, 24) :: stretchWords j w) False m)
      ⟨btcdRV64EngineStepBase + word 768, r, out⟩ := by
  obtain ⟨total, same, frame, extra, keeps, hold⟩ := F.crosses h s inner
  have code := (N.code _ _ extra).step
  obtain ⟨read, _, align⟩ := h.frames.spans
  refine Served.block (Stepping.program_fails code.2.2 code.1 bad stack keeps.1
    (slot_first 8 read align (by decide) (by decide)))
    fun ⟨pc, r1, m1⟩ ⟨pc1, sp1, g1, _, res1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 res1 mem1
  rw [show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc1
  subst pc1 mem1
  refine Served.block (Loop.breaks (w := { w with I := headless j.pl.vm w.I })
    (N.loop _ _ extra) frame h.frames.area.2 hold (sp1.trans (BitVec.sub_add_cancel _ _))
    (g1.trans thread) (by rw [res1]; exact bad))
    fun t ⟨pc3, sp3, g3, res, mem3⟩ => .done ⟨pc3, sp3, g3, iff_of_false res id, cost + price, ?_⟩
  rw [mem3]
  exact total

end BtcLean.Impl.ISA.RV64.Loop
