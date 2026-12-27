import BtcLean.Impl.ISA.LoopStretch
import BtcLean.Impl.ISA.RV64.LoopRoundsCode
import BtcLean.Impl.ISA.RV64.LoopStep

/-!
  # The loop calls Step on RV64

  A witness script can start with more items than the limit of the rule. So the state
  at the call of Step has no limit on the items.

  Checked claims:
  * The frame of the loop survives a stretch.
  * After Step returned nil and is not done, the loop calls it again.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words that the loop keeps in its frame: the link, and the engine in the
argument slot of its caller. -/
def Holding (link vm sp : Word) (m : Memory) : Prop :=
  readLE m sp 8 = link ∧ readLE m (sp + word 32) 8 = vm

/-- The loop calls Step at the place `w`, for a stack of any size. The word `link` is the
return address of the loop. -/
structure AtCall (j : Job) (w : Turn) (link : Word) (s : State) : Prop where
  /-- Execution is at the entry of Step. -/
  pc : s.pc = btcdRV64EngineStepBase
  /-- Step returns to the loop. -/
  back : s.regs 1 = btcdRV64ExecuteLoopBase + word 40
  /-- The stack pointer. -/
  stack : s.regs 2 = w.a.sp
  /-- The goroutine. -/
  thread : s.regs 27 = w.g
  /-- The engine. -/
  self : s.regs 10 = j.pl.vm
  /-- The memory holds the state of the rule. -/
  primed : Primed (j.under 256) w s.mem
  /-- The frame of the loop. -/
  kept : Holding link j.pl.vm w.a.sp s.mem

variable {j : Job} {w : Turn} {link : Word} {m heap : Memory} {cost : Nat}

/-- The frame of the loop survives a stretch. -/
theorem Holding.stretch (k : Holding link j.pl.vm w.a.sp m) (h : Primed (j.under 256) w m)
    (top : 40 ≤ w.a.top) (spent : GoSpent j.H w.a.sp (stretchWords j w) cost m heap) :
    Holding link j.pl.vm w.a.sp heap := by
  have one := h.stretch_word (off := 0) (n := 8) spent (.inl le_rfl) (by omega)
  rw [show w.a.sp + word 0 = w.a.sp from BitVec.add_zero _] at one
  exact ⟨one.trans k.1, (h.stretch_word (off := 32) (n := 8) spent (.inr (by decide))
    (by omega)).trans k.2⟩

/-- Step returned nil and is not done, so the loop calls it again. -/
theorem recalls {r : Nat → Word} (loop : Linked j.p w.I m (btcdRV64ExecuteLoopBase,
      btcdRV64ExecuteLoop)) (h : Primed (j.under 256) w m) (top : 40 ≤ w.a.top)
    (kept : Holding link j.pl.vm w.a.sp m) (stack : r 2 = w.a.sp) (thread : r 27 = w.g)
    (more : r 10 = 0) (good : r 11 = 0) :
    CheckedArrives j.p ⟨btcdRV64ExecuteLoopBase + word 40, r, m⟩ fun t =>
      AtCall j w link t ∧ t.mem = m := by
  obtain ⟨⟨_, r1, m1⟩, path, pc1, sp1, g1, mem1⟩ := Rounds.again loop.2.2 loop.1 more good
  dsimp only at pc1 sp1 g1 mem1
  subst pc1 mem1
  have whole := h.frame.held.base h.frame.held.read
  have area : Span j.p.readable w.a.sp 40 :=
    ⟨by have := whole.1; omega, fun i hi => whole.2 i (by omega)⟩
  obtain ⟨⟨_, r2, m2⟩, path', pc2, link2, sp2, g2, self2, mem2⟩ := Rounds.calls loop.2.2 loop.1
    (sp1.trans stack) area h.frame.aligned kept.2
  dsimp only at pc2 link2 sp2 g2 self2 mem2
  subst pc2 mem2
  exact ⟨_, path.trans path', ⟨rfl, link2, sp2, g2.trans (g1.trans thread), self2, h, kept⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.Loop
