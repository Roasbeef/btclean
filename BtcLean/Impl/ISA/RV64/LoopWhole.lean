import BtcLean.Impl.ISA.RV64.LoopCaller
import BtcLean.Impl.ISA.RV64.LoopExit

/-!
  # btcd's Execute on RV64, for any list of scripts

  Checked claims:
  * Execute returns nil if and only if every script runs under the Script rule
    and the last one leaves a true item on the top of the stack.
  * For its caller, Execute changes only the engine, the arrays of the stacks,
    the open conditionals, new heap objects and the unused part of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- Execute returned to its caller. The result is nil if and only if `good`
holds. -/
structure Returned (j : Job) (w : Turn) (link : Word) (good : Prop) (s t : State) : Prop where
  /-- The return address. -/
  pc : t.pc = link &&& ~~~1
  /-- The stack pointer. -/
  stack : t.regs 2 = w.a.sp + word 40
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- The verdict. -/
  verdict : t.regs 10 = 0 ↔ good
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H (w.a.sp + word 40) (outerWords j w) cost s.mem t.mem

variable {j : Job} {lib : Library} {w : Turn} {link : Word} {S : Scripts} {i : Nat} {s u : State}

/-- Execute returns what the loop returned. -/
theorem returns {t : State} {good : Prop}
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteBase, btcdRV64Execute))
    (first : Ready (j.under 256) w s.mem) (top : 48 ≤ w.a.top)
    (writes : Changes [(w.a.sp, 40)] s.mem u.mem) (ready : Ready (j.under 256) w u.mem)
    (saved : readLE u.mem (w.a.sp + word 24) 8 = link)
    (pc : t.pc = btcdRV64ExecuteBase + word 60 &&& ~~~1) (stack : t.regs 2 = w.a.sp + 24)
    (thread : t.regs 27 = w.g) (verdict : t.regs 10 = 0 ↔ good)
    (spent : ∃ cost, GoSpent j.H w.a.sp (stretchWords j w) cost u.mem t.mem) :
    CheckedArrives j.p t (Returned j w link good s) := by
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨cost, spent⟩ := spent
  dsimp only at pc stack thread verdict spent
  rw [show btcdRV64ExecuteBase + word 60 &&& ~~~1 = btcdRV64ExecuteBase + word 60 by decide] at pc
  subst pc
  obtain ⟨same, frame⟩ := ready.stretch spent
  have code := own _ _ (j.steady _ _ _ m ready.extra fun x mem => ⟨mem, same x mem⟩)
  have link1 : readLE m (w.a.sp + word 24) 8 = link :=
    (ready.stretch_word (off := 24) (n := 8) spent (.inr (by decide)) (by omega)).trans saved
  obtain ⟨t, path, pc, sp, g, ten, mem⟩ := Wrapper.leaves (f := w.a.sp + word 24) code.2.2 code.1
    stack (frame.load (off := 24) (by omega) rfl) link1
  refine ⟨t, path, pc, sp.trans (by rw [BitVec.add_assoc]; rfl), g.trans thread,
    by rw [ten]; exact verdict, cost, ?_⟩
  rw [mem]
  exact first.outer (by decide) (by omega) writes spent

/-- Execute runs the scripts of the list from any place on and returns the
verdict of the rule. -/
theorem execute_runs {left : Nat}
    (N : ∀ i < j.pl.count, j.pl.index ≤ i → StepNeeds (Job.at_ j S i) lib)
    (T : TurnNeeds j lib S) (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteBase, btcdRV64Execute))
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)
    (solid : ∀ i, i + 1 < j.pl.count → (S i).1 = [] → (S (i + 1)).1 ≠ [])
    (keep : 3 * j.H.charge 24 ≤ left) (lt : i < j.pl.count) (from_ : j.pl.index ≤ i)
    (inside : w.pos < (S i).1.length) (top : 48 ≤ w.a.top)
    (rich : budget S j.fee (j.H.charge 24) (i + 1) j.pl.count + left ≤ w.spare)
    (h : Called (Job.at_ j S i) w link s) (plain : readLE s.mem (j.pl.vm + 392) 8 = 0) :
    Served j.p lib (Returned j w link (Accepted (restResult j S i w)) s) s := by
  refine Served.block (h.starts own T.loop T.version top) fun u ⟨round, writes, saved⟩ => ?_
  have first := h.ready
  have ready := round.ready
  have away : ∀ x, w.a.Off x → u.mem x = s.mem x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact first.frame.held.off_base off (by omega)
  have still := area_still first.holds away
  have amount : (j.pl.vm + 416, 8) ∈ fixedWords j.pl.vm := by simp [fixedWords]
  have fields := fields_same first.holds.engine.read.1 (first.holds.engine.fixed _ amount)
    (fun x mem => away x (first.frame.off x mem)) still
  have program {m heap : Memory} (e : Engine j.p w.I (Job.at_ j S i).ctx (Job.at_ j S i).pl m)
      (kept : ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) :
      readLE heap (j.pl.vm + 392) 8 = readLE m (j.pl.vm + 392) 8 := by
    have := read_part kept (e.read.field 384 48 (by decide)).1 (off := 8) (k := 8) (by decide)
    rwa [BitVec.add_assoc] at this
  have plain1 := (program first.holds.engine fields).trans plain
  exact (scripts_exit N T C solid keep lt from_ (.inl mark) inside top rich round plain1).bind
    fun t E => Served.block (returns (j := Job.at_ j S i) own first top writes ready saved E.pc
      E.stack E.thread E.verdict E.spent)
      fun _ done => .done ⟨done.pc, done.stack, done.thread, done.verdict, done.spent⟩

end BtcLean.Impl.ISA.RV64.Loop
