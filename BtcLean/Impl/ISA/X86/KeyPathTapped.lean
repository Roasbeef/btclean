import BtcLean.Impl.ISA.X86.WitnessTurnBetween

/-!
  # Step after verifyWitnessProgram in a key spend on x86-64

  A key spend changes one word of the engine that the loop does not change in
  other spends: the pointer to the Taproot data. This module describes Step at
  its next instruction after that call.

  Checked claims:
  * The changes of the call are changes of the loop.
  * The inputs of the loop and the frame of its caller survive the call.
  * If the call returned an error, the loop returns this error.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.WitnessTurn (Between declines)

set_option maxRecDepth 65536

/-- Step works after verifyWitnessProgram, which changed the pointer to the Taproot data.
The memory `m` is the one at the end of the output script, and `heap` is the present
one. -/
structure Tapped (j : Job) (w : Turn) (o : Nat → Word) (cost : Nat) (m heap : Memory) : Prop where
  /-- The state at the end of the script. -/
  ready : Ready (j.under 256) w m
  /-- The frame of Step. -/
  kept : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248) w.I m heap
    (stepSaved j.pl.vm (btcdAMD64ExecuteLoopBase + word 31) o) 0 heap
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp (stretchWords j w) cost m heap

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {link : Word}
  {o : Nat → Word} {cost more d need : Nat} {s u : State}

/-- The loop owns the pointer to the Taproot data. -/
theorem tap_own (h : Ready (j.under need) w m) :
    GoOwned j.p j.H w.a w.I (j.pl.vm + 424#64) 8 m := by
  have : GoOwned j.p j.H w.a w.I (j.pl.vm + 384 + word 40) 8 m :=
    owned_part (h.holds.still (j.pl.vm + 384, 48) (.tail _ (.tail _ (.head _))))
      (show 40 + 8 ≤ 48 by decide)
  rwa [BitVec.add_assoc] at this

/-- A change of this pointer is a change of the loop. -/
theorem tap_spent (h : GoSpent j.H w.a.sp [(j.pl.vm + 424#64, 8)] cost m heap) :
    GoSpent j.H w.a.sp (stretchWords j w) cost m heap :=
  h.mono fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨(j.pl.vm + 384, 48), by simp [stretchWords, stillWords], 40,
      by rw [BitVec.add_assoc]; rfl, show 40 + 8 ≤ 48 by decide⟩

/-- The fields for the witness program keep their values at the end of a script. -/
theorem turn_read (h : Ready (j.under need) w m)
    (spent : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap) (off : Nat)
    (inner : 384 ≤ off ∧ off + 8 ≤ 416) :
    readLE heap (j.pl.vm + word off) 8 = readLE m (j.pl.vm + word off) 8 := by
  have := read_part (h.turn_kept (j := j.under need) spent).2
    (h.holds.engine.read.field 384 48 (by decide)).1 (off := off - 384) (k := 8) (by omega)
  rwa [BitVec.add_assoc, show (384 : Word) + word (off - 384) = word off by
    simp only [word]
    bv_omega] at this

namespace Tapped

/-- The inputs and the frame of the caller. -/
theorem steady (h : Tapped j w o cost m heap) :
    (∀ x, w.I x → heap x = m x) ∧ GoFrame j.p j.H w.a w.g w.I heap heap :=
  h.ready.stretch (j := j.under 256) h.spent

/-- The constants of the loop are still there. -/
theorem extra (h : Tapped j w o cost m heap) : j.extra w.I heap :=
  j.steady _ _ _ heap h.ready.extra fun x mem => ⟨mem, h.steady.1 x mem⟩

/-- Step after the call. -/
theorem after (h : Between j w (btcdAMD64ExecuteLoopBase + word 31) o cost m heap)
    (b : Stage j.p j.H turnLayout [(j.pl.vm + 424#64, 8)] (w.a.sp - word 248) w.g
      (w.a.depth - 248) w.I m heap (stepSaved j.pl.vm (btcdAMD64ExecuteLoopBase + word 31) o)
      more out) : Tapped j w o (cost + more) m out := by
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have second := narrow h.steady.2 (by omega) b.effect h.kept.holds b.kept.holds
  exact ⟨h.ready, b.kept, (turn_spent h.spent).trans (tap_spent second)⟩

/-- The loop returns the error that Step returned. -/
theorem breaks (h : Tapped j w o cost m u.mem) (N : TurnCode j lib d) (top : 64 ≤ w.a.top)
    (canonical : link.toNat < 2 ^ 47) (hold : Holding link j.pl.vm w.a.sp m) (start : s.mem = m)
    (run : Runs (btcdAMD64EngineStepBase + word 1157) (w.a.sp - word 248) w.g u)
    (bad : u.regs 0 ≠ 0) : Served j.p lib (Broke j w link s) u := by
  have wide := h.spent
  obtain ⟨same, frame⟩ := h.steady
  have code := N.code _ _ h.ready.extra
  have loop := N.loop _ _ h.extra
  have user := (N.clear _ _ h.extra).needs.slices.user
  have area : UserSpan j.p.readable (w.a.sp + 8) 40 :=
    user.read (frame.held.high (off := 8) (n := 40) frame.held.read (by omega))
  have up (k : Nat) : w.a.sp + 8 + word k = w.a.sp + word (8 + k) := by
    rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have link1 : readLE u.mem (w.a.sp + 8 + word 24) 8 = link := by
    rw [up]
    exact (hold.stretch h.ready (by omega) wide).1
  refine Served.block (declines h.kept code.step user (by decide) (.inr rfl) run bad)
    fun t ⟨run1, r3, mem1⟩ => ?_
  rw [show w.a.sp - word 248 + word 256 = w.a.sp + 8 by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at run1
  rw [← mem1] at loop link1
  refine Served.block (Rounds.stops loop.2.2 loop.1 run1 (by rwa [r3]) area
    (by rwa [link1])) fun t ⟨run2, r0, mem2⟩ => .done ⟨?_, by rw [r0, r3]; exact bad, cost, ?_⟩
  · rwa [link1, up] at run2
  · rw [mem2, mem1, start]
    exact wide

end Tapped

end BtcLean.Impl.ISA.X86.WitnessKeyPath
