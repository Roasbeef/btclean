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

open BtcLean.Impl.Btcd.RiscV (DisjointRead Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words that the loop may change: the frame of the loop below its return address,
and the words of a stretch. -/
def wholeWords (j : Job) (w : Turn) : List (Word × Nat) := (w.a.sp, 24) :: stretchWords j w

/-- The loop returned to its caller. The result is nil if and only if `good` holds. The
memory was `m` at the start. The loop may also change the ranges `ex`. -/
structure Over (j : Job) (w : Turn) (link : Word) (ex : List (Word × Nat)) (good : Prop)
    (m : Memory) (t : State) : Prop where
  /-- The control state. -/
  run : Runs link (w.a.sp + word 40) w.g t
  /-- The verdict. -/
  verdict : t.regs 0 = 0 ↔ good
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H w.a.sp (ex ++ wholeWords j w) cost m t.mem

variable {j : Job} {lib : Library} {w w' : Turn} {link : Word} {good same clean : Prop}
  {m heap : Memory} {s t : State} {cost d : Nat} {b : Bool} {stack : List (List UInt8)}
  {ex : List (Word × Nat)}

/-- An error is a return, and the rule does not hold. -/
theorem Broke.over (h : Broke j w link s t) (bad : ¬good) :
    Over j w link ex good s.mem t := by
  obtain ⟨run, err, cost, spent⟩ := h
  exact ⟨run, iff_of_false err bad, cost,
    spent.wider (fun _ mem => List.mem_append_right _ (.tail _ mem)) le_rfl⟩

/-- So is the check of the last stack. -/
theorem Left.over (h : Left j w link ex b stack m t) :
    Over j w link ex (TopTrue b stack) m t := by
  obtain ⟨cost, spent⟩ := h.spent
  refine ⟨h.run, h.verdict, cost, spent.wider (fun q mem => ?_) le_rfl⟩
  refine (List.mem_append.mp mem).elim (List.mem_append_left _) fun mem =>
    List.mem_append_right _ ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  · exact .tail _ (turn_words mem)

/-- The same with an equivalent verdict. -/
theorem Over.congr (h : Over j w link ex good m t) (eq : good ↔ same) :
    Over j w link ex same m t :=
  ⟨h.run, h.verdict.trans eq, h.spent⟩

/-- The same with more ranges. -/
theorem Over.widen (h : Over j w link ex good m t) {more : List (Word × Nat)}
    (sub : ∀ r ∈ ex, r ∈ more) : Over j w link more good m t := by
  obtain ⟨cost, spent⟩ := h.spent
  exact ⟨h.run, h.verdict, cost, spent.wider (fun _ mem => (List.mem_append.mp mem).elim
    (fun mem => List.mem_append_left _ (sub _ mem)) (List.mem_append_right _)) le_rfl⟩

/-- The same with the changes before. -/
theorem Over.after (h : Over j w link ex good heap t)
    (first : GoSpent j.H w.a.sp (ex ++ stretchWords j w) cost m heap) :
    Over j w link ex good m t := by
  obtain ⟨more, spent⟩ := h.spent
  exact ⟨h.run, h.verdict, _, (first.wider (fun _ mem => (List.mem_append.mp mem).elim
    (List.mem_append_left _) fun mem => List.mem_append_right _ (.tail _ mem)) le_rfl).trans spent⟩

/-- The return after a stretch, as the return of the whole. -/
theorem Over.back (h : Over j w' link ex good m t)
    (went : Went (j.under 256) w w' cost s.mem m) : Over j w link ex good s.mem t := by
  obtain ⟨more, spent⟩ := h.spent
  obtain ⟨sameA, sameG, -⟩ := went.same
  have run := h.run
  rw [sameA, sameG] at run
  have split (v : Turn) : ex ++ wholeWords j v = (ex ++ (v.a.sp, 24) :: (v.a.sp + word 8, 8) ::
      stillWords j.pl.vm) ++ cells j.pl v.conds v.room j.ctx.sigVersion :=
    (List.append_assoc ex ((v.a.sp, 24) :: (v.a.sp + word 8, 8) :: stillWords j.pl.vm) _).symm
  rw [split] at spent
  refine ⟨run, h.verdict, cost + more, ?_⟩
  rw [split]
  exact went.joined ((loop_stretch went.spent).wider (fun q mem =>
    (split w ▸ List.mem_append_right ex (.tail _ mem) : q ∈ (ex ++ (w.a.sp, 24) ::
      (w.a.sp + word 8, 8) :: stillWords j.pl.vm) ++ cells j.pl w.conds w.room j.ctx.sigVersion))
    le_rfl)
    (by rw [sameA]; exact fun _ => id) spent

/-- The loop may change the ranges `ex` of the engine besides its own words. The code of Execute
and the other premises do not need them. -/
def Spared (j : Job) (ex : List (Word × Nat)) : Prop :=
  (∀ r ∈ ex, Inside r (j.pl.vm, 440)) ∧
    ∀ I m, j.extra I m → ∃ K, j.extra K m ∧ ∀ x, K x → I x ∧ Outside ex x

/-- No range is always fine. -/
theorem Spared.none : Spared j [] := ⟨nofun, fun I _ facts => ⟨I, facts, fun _ mem => ⟨mem, nofun⟩⟩⟩

/-- Execute calls the loop and returns its verdict. -/
theorem execute_over (T : TurnCode j lib d)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0) (top : 64 ≤ w.a.top)
    (h : Called j w link s) (spared : Spared j ex)
    (go : ∀ u, Round j w (btcdAMD64ExecuteBase + word 48) u →
      (∀ x, w.a.Off x → u.mem x = s.mem x) →
      Served j.p lib (Over j w (btcdAMD64ExecuteBase + word 48) ex good u.mem) u) :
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
  obtain ⟨K, extra, sub⟩ := spared.2 _ _ ready.extra
  have off : RV64.Span w.a.Off j.pl.vm 440 := ready.holds.engine_off ready.frame
  have same : ∀ x, K x → t.mem x = u.mem x := fun x mem => by
    refine spent.kept x (ready.frame.safe x (sub x mem).1) fun r one => ?_
    rcases List.mem_append.mp one with one | one
    · exact (sub x mem).2 r one
    rcases List.mem_cons.mp one with rfl | one
    · exact ready.frame.held.off_base (ready.frame.off x (sub x mem).1) (by omega)
    rcases List.mem_append.mp one with one | one
    · rcases List.mem_cons.mp one with rfl | one
      · exact ready.frame.held.off_high (ready.frame.off x (sub x mem).1) (by omega)
      · exact (ready.holds.still r one).apart x (sub x mem).1
    · exact (ready.holds.owned r one).apart x (sub x mem).1
  have link1 : readLE t.mem (w.a.sp + word 56) 8 = link := by
    refine (spent.read (ready.frame.slot (off := 56) (k := 8) (by omega)) fun r mem => ?_).trans
      saved
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨o, eq, fits⟩ := spared.1 r mem
      have inner : RV64.Span w.a.Off r.1 r.2 := eq ▸ off.field o r.2 fits
      have apart : DisjointRead (w.a.sp + word 56) 8 r.1 r.2 :=
        ready.frame.held.apart inner (by omega)
      exact apart.flip
    rcases List.mem_cons.mp mem with rfl | mem
    · have := ready.frame.clear (l := 0) (n := 24) (off := 56) (k := 8) (by omega) (by omega)
        (by omega)
      rwa [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at this
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ready.frame.clear (by omega) (by omega) (by omega)
      · exact ((ready.holds.still r mem).frame ready.frame (by omega)).flip
    · exact ((ready.holds.owned r mem).frame ready.frame (by omega)).flip
  exact Served.block (returns user h.canonical (own _ _ (j.steady _ _ _ _ extra fun x mem =>
    ⟨mem, same x mem⟩)) first top writes link1 L.run L.verdict spared.1 ⟨cost, spent⟩)
    fun _ done => .done done

end BtcLean.Impl.ISA.X86.Loop
