import BtcLean.Impl.ISA.LoopLate
import BtcLean.Impl.ISA.RV64.LoopTurned

/-!
  # Step between two scripts on RV64

  After some scripts Step calls functions before it goes on with the next script:
  after the output script of a P2SH input, and after the script that leaves a
  witness program.

  Checked claims:
  * A call that changes only the main stack, the header of the list of scripts and
    ranges outside of the loop keeps all that Step needs later.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Step has counted a script and calls functions before it goes on. The memory `m`
is the one at the end of that script, and `heap` is the present one. The index is
`n` now. -/
structure Passing (j : Job) (w : Turn) (back link : Word) (n : Nat) (rs : List (Word × Nat))
    (cost : Nat) (m heap : Memory) : Prop where
  /-- The state at the end of the script. -/
  ready : Ready (j.under 256) w m
  /-- The frame of Step, its code and the engine. -/
  frames : Frames j.p j.H w.a w.g w.I j.pl.vm heap
  /-- The saved words of Step. -/
  keeps : Keeps back j.pl.vm w.a.sp heap
  /-- The frame of the loop. -/
  hold : Holding link j.pl.vm w.a.sp heap
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp rs cost m heap
  /-- The inputs have not changed. -/
  same : ∀ x, w.I x → heap x = m x
  /-- The fields for the witness program have not changed. -/
  fields : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x
  /-- The index of the next script. -/
  index : readLE heap (j.pl.vm + 152) 8 = word n
  /-- The altstack is empty, and no opcode is counted. -/
  zeros : readLE heap (j.pl.vm + 328) 8 = 0 ∧ readLE heap (j.pl.vm + 376) 8 = 0

variable {j : Job} {w : Turn} {m heap out : Memory} {link back : Word} {n cost more : Nat}
  {rs qs ex : List (Word × Nat)}

/-- The loop owns the words that change after the script. -/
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

namespace Passing

/-- The facts do not depend on the list of changes. -/
theorem wider (h : Passing j w back link n rs cost m heap) (sub : ∀ r ∈ rs, r ∈ qs) :
    Passing j w back link n qs cost m heap :=
  { h with spent := h.spent.wider sub le_rfl }

/-- The routine owns all words that a call changes. -/
theorem owns (h : Passing j w back link n rs cost m heap) (E : Extra j w ex m) :
    ∀ r ∈ ex ++ lateWords j.pl, GoOwned j.p j.H w.a w.I r.1 r.2 heap := fun r one =>
  ((List.mem_append.mp one).elim (fun one => (E r one).1) (h.ready.late_own r)).after
    h.spent.grown

/-- The facts survive changes of these words. -/
theorem late (h : Passing j w back link n rs cost m heap) (E : Extra j w ex m)
    (s : GoSpent j.H w.a.sp (ex ++ lateWords j.pl) more heap out)
    (keeps : Keeps back j.pl.vm w.a.sp out) (hold : Holding link j.pl.vm w.a.sp out) :
    Passing j w back link n (rs ++ (ex ++ lateWords j.pl)) (cost + more) m out := by
  obtain ⟨index, alt, count⟩ := h.ready.late_words (j := j.under 256) E h.spent s
  exact {
    ready := h.ready
    frames := h.frames.after s fun x mem r one => (h.owns E r one).apart x mem
    keeps := keeps
    hold := hold
    spent := (h.spent.wider (fun _ => List.mem_append_left _) le_rfl).trans
      (s.wider (fun _ => List.mem_append_right _) le_rfl)
    same := fun x mem => (s.kept x (h.frames.frame.safe x mem) fun r one =>
      (h.owns E r one).apart x mem).trans (h.same x mem)
    fields := fun x hit => (h.ready.late_kept (j := j.under 256) E h.spent s
      (q := (j.pl.vm + 384, 48)) (.inl (.tail _ (.tail _ (.head _)))) (off := 384) (n := 48)
      (.refl) (by decide) (by decide) x hit).trans (h.fields x hit)
    index := index.trans h.index
    zeros := ⟨alt.trans h.zeros.1, count.trans h.zeros.2⟩ }

/-- The facts survive a call from Step. -/
theorem called (h : Passing j w back link n rs cost m heap) (E : Extra j w ex m)
    (s : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: qs) more heap out)
    (inner : ∀ r ∈ qs, r ∈ ex ++ lateWords j.pl) :
    Passing j w back link n (rs ++ (ex ++ lateWords j.pl)) (cost + more) m out := by
  have clear : ∀ x, ¬w.a.Off x → Outside qs x := fun x near r mem => by
    by_contra! inside
    obtain ⟨o, lt, rfl⟩ := Hits.offset (r := r) inside
    exact near ((h.owns E r (inner r mem)).off.2 o lt)
  obtain ⟨keeps, hold⟩ := kept_frames h.frames.frame h.frames.area.1 h.frames.area.2 s clear h.keeps
    h.hold
  exact h.late E ((spent_up h.frames.frame (by decide) h.frames.area.1 s).wider inner le_rfl) keeps
    hold

end Passing

end BtcLean.Impl.ISA.RV64.Loop
