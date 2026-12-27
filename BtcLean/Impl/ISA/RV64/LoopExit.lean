import BtcLean.Impl.ISA.RV64.LoopLeaves
import BtcLean.Impl.ISA.RV64.LoopRuns
import BtcLean.Impl.ISA.RV64.LoopScripts

/-!
  # The exit of btcd's loop on RV64

  Checked claims:
  * The loop returns nil if and only if every script from the present place on
    runs under the Script rule and the last one leaves a true item on the top of
    the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The loop returned to its caller. Only the words of the engine and the argument slot of
Step have changed. -/
abbrev Exited (j : Job) (w : Turn) (link : Word) (good : Prop) (m : Memory) (t : State) : Prop :=
  Over j w link (stretchWords j w) good m t

variable {j : Job} {lib : Library} {w w' : Turn} {link : Word} {S : Scripts} {i cost : Nat}
  {s t : State} {m heap : Memory} {good : Prop}

/-- The exit after a stretch, as the exit of the whole. -/
theorem Exited.back (h : Exited j w' link good heap t)
    (went : Went (j.under 256) w w' cost m heap) : Exited j w link good m t := by
  obtain ⟨_, spent⟩ := h.spent
  exact ⟨h.pc, h.stack.trans (by rw [went.same.1]), h.thread.trans went.same.2.1, h.verdict, _,
    went.spent_trans (w' := w') spent⟩

/-- The same for a loop that writes other ranges too. -/
theorem Over.back {ex : List (Word × Nat)}
    (h : Over j w' link (ex ++ stretchWords j w') good heap t)
    (went : Went (j.under 256) w w' cost m heap) :
    Over j w link (ex ++ stretchWords j w) good m t := by
  obtain ⟨more, spent⟩ := h.spent
  have split (v : Turn) : ex ++ stretchWords j v =
      (ex ++ (v.a.sp + word 8, 8) :: stillWords j.pl.vm) ++
        cells j.pl v.conds v.room j.ctx.sigVersion := (List.append_assoc _ _ _).symm
  rw [split] at spent
  have first : GoSpent j.H w.a.sp (stretchWords j w) cost m heap := loop_stretch went.spent
  refine ⟨h.pc, h.stack.trans (by rw [went.same.1]), h.thread.trans went.same.2.1, h.verdict,
    cost + more, ?_⟩
  rw [split]
  exact went.joined (first.wider (fun q one => (split w ▸ List.mem_append_right ex one :
    q ∈ (ex ++ (w.a.sp + word 8, 8) :: stillWords j.pl.vm) ++
      cells j.pl w.conds w.room j.ctx.sigVersion)) le_rfl)
    (by rw [went.same.1]; exact fun _ => id) spent

/-- The exit after changes that the loop may make. -/
theorem Exited.after (h : Exited j w link good heap t)
    (s : GoSpent j.H w.a.sp (stretchWords j w) cost m heap) : Exited j w link good m t := by
  obtain ⟨_, spent⟩ := h.spent
  exact ⟨h.pc, h.stack, h.thread, h.verdict, _, s.trans spent⟩

/-- An error is an exit for a script that the rule refuses. -/
theorem Broke.exits (h : Broke j w link s t) (bad : ¬good) : Exited j w link good s.mem t := by
  obtain ⟨pc, sp, g, some, spent⟩ := h
  exact ⟨pc, sp, g, iff_of_false some bad, spent⟩

/-- The final check of a spend without a witness program, or with one of a later version. -/
theorem rules_base {m heap : Memory} (e : Engine j.p w.I j.ctx j.pl m)
    (same : ∀ x, w.I x → heap x = m x) (fields : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x)
    (zero : j.pl.tap = 0)
    (plain : readLE m (j.pl.vm + 392) 8 = 0 ∨ readLE m (j.pl.vm + 384) 8 ≠ 0) :
    FinalCheck.Rules j.p j.pl.vm 1 heap false := by
  have part (off : Nat) (fits : off + 8 ≤ 48) :
      readLE heap (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part fields (e.read.field 384 48 (by decide)).1 fits
  have flags : readLE heap j.pl.vm 4 = readLE m j.pl.vm 4 :=
    read_first (n := 128) (fun x hit => by
      obtain ⟨o, lt, rfl⟩ := hit.offset
      exact same _ ((e.fixed (j.pl.vm, 128) (.head _)).2 o lt))
      (by have := e.read.1; omega) (by decide)
  refine ⟨.inr rfl, ?_, (part 40 (by decide)).trans (e.tap.trans zero),
    .inr (plain.imp (part 8 (by decide)).trans fun some none => some
      ((part 0 (by decide)).symm.trans none))⟩
  rw [flags, e.flags]
  cases j.ctx.flags
  decide +revert +kernel

/-- The loop runs the scripts of the list from any place on. It returns the verdict
of the rule. -/
theorem scripts_exit {left : Nat}
    (N : ∀ i < j.pl.count, j.pl.index ≤ i → StepNeeds (Job.at_ j S i) lib)
    (T : TurnNeeds j lib S) (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (solid : ∀ i, i + 1 < j.pl.count → (S i).1 = [] → (S (i + 1)).1 ≠ [])
    (keep : 3 * j.H.charge 24 ≤ left) (lt : i < j.pl.count) (from_ : j.pl.index ≤ i)
    (mark : (∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨ 2 ≤ i)
    (inside : w.pos < (S i).1.length) (top : 48 ≤ w.a.top)
    (rich : budget S j.fee (j.H.charge 24) (i + 1) j.pl.count + left ≤ w.spare)
    (h : Round (Job.at_ j S i) w link s) (plain : readLE s.mem (j.pl.vm + 392) 8 = 0) :
    Served j.p lib (Exited (Job.at_ j S i) w link (Accepted (restResult j S i w)) s.mem) s := by
  refine (scripts_run N T solid (by omega) lt from_ mark inside (by omega) rich h plain).bind
    fun t out => ?_
  rcases out with ⟨e, bad, broke⟩ | ⟨stack, good, n, w', m, F⟩
  · refine .done (broke.exits ?_)
    rw [bad]
    exact id
  obtain ⟨sameA, sameG⟩ := F.same
  have last := F.ended.ready
  have after := F.ended.spent
  have kept := (last.stretch (turn_spent (w := w') (advance_turn after))).1
  have others := (last.turn_kept (advance_turn after)).2
  refine (F.ended.leaves (clean := false) T.loop C (by rw [sameA]; exact top) ?_ ?_
    fun heap one two => ?_).bind fun v L => ?_
  · have := T.deep
    have : j.need + 256 ≤ w'.a.depth := last.area.1
    omega
  · have one : _ + w'.spare ≤ j.H.room m := last.enough
    have two : j.H.room m ≤ j.H.room t.mem + j.H.charge 24 := after.grown.room
    have := F.spare
    change j.H.charge 24 + j.H.charge 24 ≤ j.H.room t.mem
    omega
  · exact rules_base (j := Job.at_ j S n) last.holds.engine
      (fun x mem => (one x mem).trans (kept x mem)) (fun x mem => (two x mem).trans (others x mem))
      T.base.2 (.inl F.plain)
  obtain ⟨cost, before⟩ := F.spent
  obtain ⟨more, then_⟩ := L.spent
  rw [sameA] at then_
  refine .done ⟨L.pc, L.stack.trans (by rw [sameA]), L.thread.trans sameG, ?_, _,
    before.trans (turn_spent then_)⟩
  rw [good, ← F.top]
  exact L.verdict

end BtcLean.Impl.ISA.RV64.Loop
