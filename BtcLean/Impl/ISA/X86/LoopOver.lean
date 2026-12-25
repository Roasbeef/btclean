import BtcLean.Impl.ISA.LoopWitnessJob
import BtcLean.Impl.ISA.X86.LoopLeaves
import BtcLean.Impl.ISA.X86.LoopWhole

/-!
  # The return of btcd's loop on x86-64

  Checked claims:
  * An error of a script and the check of the last stack both end in a return to the caller
    of the loop. The changes are those of the whole loop.
  * Execute gives the verdict of its loop.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words that the loop may change: the frame of the loop below its return address,
and the words of a stretch. -/
def wholeWords (j : Job) (w : Turn) : List (Word × Nat) := (w.a.sp, 24) :: stretchWords j w

/-- The loop returned to its caller. The result is nil if and only if `good` holds. The
memory was `m` at the start. -/
structure Over (j : Job) (w : Turn) (link : Word) (good : Prop) (m : Memory) (t : State) :
    Prop where
  /-- The control state. -/
  run : Runs link (w.a.sp + word 40) w.g t
  /-- The verdict. -/
  verdict : t.regs 0 = 0 ↔ good
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H w.a.sp (wholeWords j w) cost m t.mem

variable {j : Job} {lib : Library} {w w' : Turn} {link : Word} {good same clean : Prop}
  {m heap : Memory} {s t : State} {cost d : Nat} {b : Bool} {stack : List (List UInt8)}

/-- An error is a return, and the rule does not hold. -/
theorem Broke.over (h : Broke j w link s t) (bad : ¬good) : Over j w link good s.mem t := by
  obtain ⟨run, err, cost, spent⟩ := h
  exact ⟨run, iff_of_false err bad, cost, spent.wider (fun _ mem => .tail _ mem) le_rfl⟩

/-- So is the check of the last stack. -/
theorem Left.over (h : Left j w link b stack m t) : Over j w link (TopTrue b stack) m t := by
  obtain ⟨cost, spent⟩ := h.spent
  exact ⟨h.run, h.verdict, cost, spent.wider (fun q mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (turn_words mem)) le_rfl⟩

/-- The same with an equivalent verdict. -/
theorem Over.congr (h : Over j w link good m t) (eq : good ↔ same) : Over j w link same m t :=
  ⟨h.run, h.verdict.trans eq, h.spent⟩

/-- The same with the changes before. -/
theorem Over.after (h : Over j w link good heap t)
    (first : GoSpent j.H w.a.sp (stretchWords j w) cost m heap) : Over j w link good m t := by
  obtain ⟨more, spent⟩ := h.spent
  exact ⟨h.run, h.verdict, _, (first.wider (fun _ mem => .tail _ mem) le_rfl).trans spent⟩

/-- The return after a stretch, as the return of the whole. -/
theorem Over.back (h : Over j w' link good m t) (went : Went (j.under 256) w w' cost s.mem m) :
    Over j w link good s.mem t := by
  obtain ⟨more, spent⟩ := h.spent
  obtain ⟨sameA, sameG, -⟩ := went.same
  have run := h.run
  rw [sameA, sameG] at run
  have split (v : Turn) : wholeWords j v = ((v.a.sp, 24) :: (v.a.sp + word 8, 8) ::
      stillWords j.pl.vm) ++ cells j.pl v.conds v.room j.ctx.sigVersion := rfl
  rw [split] at spent
  refine ⟨run, h.verdict, cost + more, ?_⟩
  rw [split]
  exact went.joined ((loop_stretch went.spent).wider (fun _ mem => .tail _ mem) le_rfl)
    (by rw [sameA]; exact fun _ => id) spent

/-- Execute calls the loop and returns its verdict. -/
theorem execute_over (T : TurnCode j lib d)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0) (top : 64 ≤ w.a.top)
    (h : Called j w link s)
    (go : ∀ u, Round j w (btcdAMD64ExecuteBase + word 48) u →
      (∀ x, w.a.Off x → u.mem x = s.mem x) →
      Served j.p lib (Over j w (btcdAMD64ExecuteBase + word 48) good u.mem) u) :
    Served j.p lib (Returned j w link good s) s := by
  have first := h.ready
  have user := (T.clear _ _ first.extra).needs.slices.user
  refine Served.block (h.starts user own T.loop version top) fun u ⟨round, writes, saved⟩ => ?_
  have ready := round.step.ready
  have away : ∀ x, w.a.Off x → u.mem x = s.mem x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact first.frame.held.off_base off (by omega)
  refine (go u round away).bind fun t L => ?_
  change Served j.p lib _ t
  obtain ⟨cost, spent⟩ := L.spent
  obtain ⟨same, frame⟩ := loop_kept ready (by omega) spent
  have link1 : readLE t.mem (w.a.sp + word 56) 8 = link := by
    refine (spent.read (ready.frame.slot (off := 56) (k := 8) (by omega)) fun r mem => ?_).trans
      saved
    rcases List.mem_cons.mp mem with rfl | mem
    · have := ready.frame.clear (l := 0) (n := 24) (off := 56) (k := 8) (by omega) (by omega)
        (by omega)
      rwa [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at this
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ready.frame.clear (by omega) (by omega) (by omega)
      · exact ((ready.holds.still r mem).frame ready.frame (by omega)).flip
    · exact ((ready.holds.owned r mem).frame ready.frame (by omega)).flip
  exact Served.block (returns user h.canonical own first top writes ready link1 same frame L.run
    L.verdict ⟨cost, spent⟩) fun _ done => .done done

end BtcLean.Impl.ISA.X86.Loop
