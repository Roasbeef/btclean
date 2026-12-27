import BtcLean.Impl.ISA.X86.LoopCaller
import BtcLean.Impl.ISA.X86.LoopLeaves
import BtcLean.Impl.ISA.X86.LoopScripts

/-!
  # btcd's Execute on x86-64, for any list of scripts

  Checked claims:
  * Execute returns nil if and only if every script runs under the Script rule
    and the last one leaves a true item on the top of the stack.
  * For its caller, Execute changes only the engine, the arrays of the stacks,
    the open conditionals, new heap objects and the unused part of the stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- Execute returned to its caller. The result is nil if and only if `good`
holds. -/
structure Returned (j : Job) (w : Turn) (link : Word) (good : Prop) (s t : State) : Prop where
  /-- The control state. -/
  run : Runs link (w.a.sp + word 64) w.g t
  /-- The verdict. -/
  verdict : t.regs 0 = 0 ↔ good
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H (w.a.sp + word 56) ((j.pl.vm, 440) :: outerWords j w) cost
    s.mem t.mem

variable {j : Job} {lib : Library} {w : Turn} {link : Word} {S : Scripts} {i d : Nat} {s u : State}

/-- The words of a change between two scripts are words of a stretch. -/
theorem turn_words {q : Word × Nat} (mem : q ∈ turnWords j.pl) : q ∈ stretchWords j w := by
  simp only [turnWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stretchWords, stillWords, cells, openWords]

/-- The inputs and the frame survive the whole loop, which also uses the 24 bytes
above the frame of Step. -/
theorem loop_kept {m heap : Memory} {cost : Nat} (h : Ready j w m) (top : 24 ≤ w.a.top)
    (s : GoSpent j.H w.a.sp ((w.a.sp, 24) :: stretchWords j w) cost m heap) :
    (∀ x, w.I x → heap x = m x) ∧ GoFrame j.p j.H w.a w.g w.I heap heap := by
  have spare : ∀ x, w.I x → Outside ((w.a.sp, 24) :: stretchWords j w) x := fun x mem r one => by
    rcases List.mem_cons.mp one with rfl | one
    · exact h.frame.held.off_base (h.frame.off x mem) top
    rcases List.mem_append.mp one with one | one
    · rcases List.mem_cons.mp one with rfl | one
      · exact h.frame.held.off_high (h.frame.off x mem) (by omega)
      · exact (h.holds.still r one).apart x mem
    · exact (h.holds.owned r one).apart x mem
  exact ⟨fun x mem => s.kept x (h.frame.safe x mem) (spare x mem), (s.frame h.frame spare).rebase⟩

/-- Execute returns what the loop returned. The loop may also have changed the ranges `ex` of the
engine. -/
theorem returns {J : Word → Prop} {t : State} {good : Prop} {ex : List (Word × Nat)}
    (user : Canonical j.p) (canonical : link.toNat < 2 ^ 47)
    (code : Linked j.p J t.mem (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (first : Ready (j.under 256) w s.mem) (top : 64 ≤ w.a.top)
    (writes : Changes [(w.a.sp, 56)] s.mem u.mem)
    (saved : readLE t.mem (w.a.sp + word 56) 8 = link)
    (run : Runs (btcdAMD64ExecuteBase + word 48) (w.a.sp + word 40) w.g t)
    (verdict : t.regs 0 = 0 ↔ good)
    (inside : ∀ r ∈ ex, Inside r (j.pl.vm, 440))
    (spent : ∃ cost, GoSpent j.H w.a.sp (ex ++ (w.a.sp, 24) :: stretchWords j w) cost u.mem
      t.mem) :
    CheckedArrives j.p t (Returned j w link good s) := by
  obtain ⟨cost, spent⟩ := spent
  have held := first.frame.held
  have at_ (a b : Nat) : w.a.sp + word a + word b = w.a.sp + word (a + b) := by
    rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  have back : readLE t.mem (w.a.sp + word 40 + word 16) 8 = link := by rw [at_]; exact saved
  refine arrives_mono (Wrapper.leaves code.2.2 code.1 run
    (user.read (held.high (off := 40) (n := 24) held.read (by omega)))
    (by rwa [back])) fun v ⟨run1, value, mem⟩ => ⟨?_, by rw [value]; exact verdict, cost, ?_⟩
  · rwa [back, at_] at run1
  rw [mem]
  refine first.outer_any (rs := (j.pl.vm, 440) :: (w.a.sp, 24) :: stretchWords j w) (by omega)
    writes (spent.mono fun r mem => ?_) fun r mem => ?_
  · rcases List.mem_append.mp mem with mem | mem
    · exact ⟨_, .head _, inside r mem⟩
    · exact ⟨r, .tail _ mem, .refl r⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inl (.head _)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr ⟨0, (BitVec.add_zero _).symm, show 0 + 24 ≤ 56 by decide⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr ⟨8, rfl, show 8 + 8 ≤ 56 by decide⟩
  · exact .inl (.tail _ mem)

/-- The final check of a spend without a witness program, or with one of a later version. -/
theorem rules_base {I : Word → Prop} {m heap : Memory} (e : Engine j.p I j.ctx j.pl m)
    (same : ∀ x, I x → heap x = m x) (fields : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x)
    (zero : j.pl.tap = 0)
    (plain : readLE m (j.pl.vm + 392) 8 = 0 ∨ readLE m (j.pl.vm + 384) 8 ≠ 0) :
    FinalCheck.Rules j.p j.pl.vm heap true false := by
  have part (off : Nat) (fits : off + 8 ≤ 48) :
      readLE heap (j.pl.vm + (384 + word off)) 8 = readLE m (j.pl.vm + (384 + word off)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part fields (e.read.field 384 48 (by decide)).1 fits
  have flags : readLE heap j.pl.vm 4 = readLE m j.pl.vm 4 :=
    read_first (n := 128) (fun x hit => by
      obtain ⟨o, lt, rfl⟩ := hit.offset
      exact same _ ((e.fixed (j.pl.vm, 128) (.head _)).2 o lt))
      (by have := e.read.1; omega) (by decide)
  refine ⟨?_, (part 40 (by decide)).trans (e.tap.trans zero),
    .inr (plain.imp (part 8 (by decide)).trans fun some => by
      have at_ : j.pl.vm + (384 + word 0) = j.pl.vm + 384 := rfl
      rw [← at_, part 0 (by decide)]
      exact some)⟩
  rw [flags, e.flags]
  cases j.ctx.flags
  decide +revert +kernel

/-- Execute runs the scripts of the list from any place on and returns the
verdict of the rule. -/
theorem execute_scripts {left : Nat} (N : ∀ i < j.pl.count, StepNeeds (j.script S i) lib d)
    (T : TurnNeeds j lib d S)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)
    (solid : ∀ i, i + 1 < j.pl.count → (S i).1 = [] → (S (i + 1)).1 ≠ [])
    (keep : 2 * j.H.charge 24 ≤ left) (lt : i < j.pl.count)
    (inside : w.pos < (S i).1.length) (top : 64 ≤ w.a.top)
    (rich : budget S j.fee (j.H.charge 24) (i + 1) j.pl.count + left ≤ w.spare)
    (h : Called (j.script S i) w link s) (plain : readLE s.mem (j.pl.vm + 392) 8 = 0) :
    Served j.p lib (Returned j w link (Accepted (restResult j S i w)) s) s := by
  have first := h.ready
  have user := (T.clear _ _ first.extra).needs.slices.user
  refine Served.block (h.starts user own T.loop T.version top)
    fun u ⟨round, writes, saved⟩ => ?_
  have ready := round.step.ready
  have away : ∀ x, w.a.Off x → u.mem x = s.mem x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact first.frame.held.off_base off (by omega)
  have still := area_still first.holds away
  have amount : (j.pl.vm + 416, 8) ∈ fixedWords j.pl.vm := by simp [fixedWords]
  have fields := fields_same first.holds.engine.read.1 (first.holds.engine.fixed _ amount)
    (fun x mem => away x (first.frame.off x mem)) still
  have program {m heap : Memory} (e : Engine j.p w.I (j.script S i).ctx (j.script S i).pl m)
      (kept : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) :
      readLE heap (j.pl.vm + 392) 8 = readLE m (j.pl.vm + 392) 8 := by
    have := read_part kept (e.read.field 384 48 (by decide)).1 (off := 8) (k := 8) (by decide)
    rwa [BitVec.add_assoc] at this
  have plain1 := (program first.holds.engine fields).trans plain
  refine (scripts_run N T mark solid (by omega) (by decide) lt inside top rich round plain1).bind
    fun t out => ?_
  rcases out with ⟨e, bad, run, err, cost, spent⟩ | ⟨stack, good, n, w', m, F⟩
  · obtain ⟨same, frame⟩ := ready.stretch spent
    have link1 := (ready.stretch_word (off := 56) (n := 8) spent (.inr (by decide))
      (show 56 + 8 ≤ w.a.top by omega)).trans saved
    refine Served.block (returns (j := j.script S i) (ex := []) user h.canonical
      (own _ _ (j.steady _ _ _ t.mem ready.extra fun x mem => ⟨mem, same x mem⟩)) first top writes
      link1 run ?_ nofun ⟨cost, spent.wider (fun _ mem => .tail _ mem) le_rfl⟩)
      fun _ done => .done ⟨done.run, done.verdict, done.spent⟩
    rw [bad]
    exact iff_of_false err id
  obtain ⟨sameA, sameG⟩ := F.same
  have last := F.ended.ready
  have after := F.ended.spent
  have kept := (last.stretch (turn_spent (w := w') (advance_turn after))).1
  have others := (last.turn_kept (advance_turn after)).2
  refine (F.ended.leaves (clean := false) (T.script n) C (by rw [sameA]; exact top) ?_
    (by decide) ?_ fun heap one two => ?_).bind fun v L => ?_
  · have := T.deep
    have : j.need + 256 ≤ w'.a.depth := last.area.1
    omega
  · have one : _ + w'.spare ≤ j.H.room m := last.enough
    have two : j.H.room m ≤ j.H.room t.mem + j.H.charge 24 := after.grown.room
    have := F.spare
    change j.H.charge 24 ≤ j.H.room t.mem
    omega
  · exact rules_base (j := j.script S n) last.holds.engine
      (fun x mem => (one x mem).trans (kept x mem)) (fun x mem => (two x mem).trans (others x mem))
      T.base.2 (.inl F.plain)
  obtain ⟨cost, before⟩ := F.spent
  obtain ⟨more, then_⟩ := L.spent
  rw [sameA] at then_
  have total : GoSpent j.H w.a.sp ((w.a.sp, 24) :: stretchWords (j.script S i) w) _ u.mem v.mem :=
    (before.wider (fun _ mem => .tail _ mem) le_rfl).trans (then_.wider (fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact .tail _ (turn_words (j := j.script S i) mem)) le_rfl)
  obtain ⟨same, frame⟩ := loop_kept ready (by omega) total
  have link1 : readLE v.mem (w.a.sp + word 56) 8 = link := by
    have one := L.words 56 (by decide) (by rw [sameA]; omega)
    rw [sameA] at one
    exact (one.trans (ready.stretch_word (off := 56) (n := 8) before (.inr (by decide))
      (show 56 + 8 ≤ w.a.top by omega))).trans saved
  refine Served.block (returns (j := j.script S i) (ex := []) user h.canonical
    (own _ _ (j.steady _ _ _ v.mem ready.extra fun x mem => ⟨mem, same x mem⟩)) first top writes
    link1 (by have := L.run; rwa [sameA, sameG] at this)
    (good := Accepted (restResult j S i w)) ?_ nofun ⟨_, total⟩)
    fun _ done => .done ⟨done.run, done.verdict, done.spent⟩
  rw [good, ← F.top]
  exact L.verdict

end BtcLean.Impl.ISA.X86.Loop
