import BtcLean.Impl.ISA.RV64.FinalCheckMarked
import BtcLean.Impl.ISA.RV64.LoopLeaves

/-!
  # The end of btcd's loop after a Taproot mark on RV64

  Checked claims:
  * `Halted.marked`: if the Taproot data have the mark for a success, then the loop returns
    nil, whatever is on the main stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {t : State} {link : Word}
  {items : List Item}

/-- The loop returns nil for a marked spend. -/
theorem Resting.marked (h : Resting j w link items t)
    (N : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop))
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (top : 48 ≤ w.a.top) (deep : 208 ≤ w.a.depth)
    (mark : ∀ heap, GoSpent j.H w.a.sp [] 0 t.mem heap → Marked j.p j.pl.vm heap) :
    Served j.p lib (Over j w link [] True t.mem) t := by
  obtain ⟨pc, r, m1⟩ := t
  obtain ⟨pc, stack, thread, ⟨done, good⟩, hold, extra, stage, -, -, -, -, -⟩ := h
  dsimp only at pc stack thread done good hold extra stage mark
  subst pc
  have frame : GoFrame j.p j.H w.a w.g w.I m1 m1 := stage.frame
  have loop := N _ _ extra
  have whole := frame.held.base frame.held.read
  have area : Span j.p.readable w.a.sp 40 :=
    ⟨by have := whole.1; omega, fun i hi => whole.2 i (by omega)⟩
  refine Served.block (Rounds.checks loop.2.2 loop.1 done good stack area frame.aligned hold.2)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, self1, last1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 self1 last1 mem1
  subst pc1 mem1
  let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  have calls : Calls (ground j v m1) w.a.depth btcdRV64CheckErrorConditionBase
      ⟨btcdRV64CheckErrorConditionBase, r1, m1⟩ := by
    refine ⟨rfl, by dsimp only; rw [link1]; decide, g1.trans thread, ?_⟩
    dsimp only
    rw [sp1]
    exact stage.enter le_rfl top
  refine checkMarked (C v m1 extra) calls deep self1 (fun heap one => ?_)
    fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ spent2 nil => ?_
  · dsimp only at one
    rw [sp1] at one
    exact mark heap one
  dsimp only at pc2 sp2 g2 spent2 nil
  rw [link1] at pc2
  subst pc2
  rw [sp1] at spent2
  have loop2 := N _ _ (j.steady _ _ _ m2 extra fun x mem =>
    ⟨mem, spent2.kept x (frame.safe x mem) nofun⟩)
  have link2 : readLE m2 w.a.sp 8 = link := by
    have slot := frame.slot (off := 0) (k := 8) (by omega)
    rw [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at slot
    exact (spent2.read slot nofun).trans hold.1
  refine Served.block (Rounds.leaves loop2.2.2 loop2.1 (sp2.trans sp1)
    (slot_first 8 area frame.aligned (by decide) (by decide)) link2)
    fun t ⟨pc, sp, g, ten, mem⟩ => .done ⟨pc, sp, g.trans (g2.trans (g1.trans thread)), ?_, _, by
      rw [mem]; exact spent2⟩
  exact iff_of_true (ten.trans nil) trivial

/-- The engine is done after a marked spend, and the loop returns nil. -/
theorem Halted.marked (h : Halted j w link items m t)
    (N : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteLoopBase, btcdRV64ExecuteLoop))
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (top : 48 ≤ w.a.top) (deep : 208 ≤ w.a.depth)
    (mark : ∀ heap, GoSpent j.H w.a.sp [] 0 t.mem heap → Marked j.p j.pl.vm heap) :
    Served j.p lib (Over j w link (turnWords j.pl) True m) t := by
  obtain ⟨cost, turn⟩ := h.spent
  exact (h.resting.marked N C top deep mark).mono fun u over => over.after turn nofun

end BtcLean.Impl.ISA.RV64.Loop
