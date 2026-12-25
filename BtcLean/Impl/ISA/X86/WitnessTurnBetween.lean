import BtcLean.Impl.ISA.LoopSaved
import BtcLean.Impl.ISA.X86.LoopForward
import BtcLean.Impl.ISA.X86.LoopStage
import BtcLean.Impl.ISA.X86.WitnessTurnCode
import BtcLean.Impl.ISA.X86.WitnessTurnEngine

/-!
  # Step between a witness program and its script on x86-64

  After the script with the witness program Step calls two functions before it goes on
  with the script of the program.

  Checked claims:
  * `Between.went`: a call that changes only the engine and the main stack keeps all
    that Step needs later.
  * `Between.breaks`: if a call returns an error, then the loop returns it.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.PayToHash (engineWrites)

/-- Step works on the witness program after the script at the place `w`. The memory
`m` is the one at the end of that script, and `heap` is the present one. The engine
has the fields `v`. -/
structure Between (j : Job) (w : Turn) (back : Word) (o : Nat → Word) (v : View) (cost : Nat)
    (m heap : Memory) : Prop where
  /-- The state at the end of the script. -/
  ready : Ready (j.under 256) w m
  /-- The frame of Step. -/
  kept : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248) w.I m heap
    (stepSaved j.pl.vm back o) 0 heap
  /-- The engine. -/
  engine : PayToHash.Engine j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I heap
    j.pl.vm j.pl.main (v.fields j.pl.main)
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {link back : Word}
  {o : Nat → Word} {v v' : View} {cost more d off : Nat} {s u : State}

namespace Between

/-- The inputs and the frame of the caller. -/
theorem steady (h : Between j w back o v cost m heap) :
    (∀ x, w.I x → heap x = m x) ∧ GoFrame j.p j.H w.a w.g w.I heap heap :=
  h.ready.stretch (turn_spent (w := w) h.spent)

/-- The constants of the loop are still there. -/
theorem extra (h : Between j w back o v cost m heap) : j.extra w.I heap :=
  j.steady _ _ _ heap h.ready.extra fun x mem => ⟨mem, h.steady.1 x mem⟩

/-- The facts survive the steps of a callee. -/
theorem went (h : Between j w back o v cost m heap)
    (b : Stage j.p j.H turnLayout (engineWrites j.pl.vm j.pl.main) (w.a.sp - word 248) w.g
      (w.a.depth - 248) w.I m heap (stepSaved j.pl.vm back o) more out)
    (e : PayToHash.Engine j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I out
      j.pl.vm j.pl.main (v'.fields j.pl.main)) :
    Between j w back o v' (cost + more) m out := by
  have deep : j.need + 256 ≤ w.a.depth := h.ready.area.1
  have second := narrow h.steady.2 (by omega) b.effect h.kept.holds b.kept.holds
  exact ⟨h.ready, b.kept, e, h.spent.trans (second.wider (fun r mem => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [turnWords]) le_rfl)⟩

/-- The loop returns the error that Step returned. -/
theorem breaks (h : Between j w (btcdAMD64ExecuteLoopBase + word 31) o v cost m u.mem)
    (N : TurnCode j lib d) (top : 64 ≤ w.a.top) (canonical : link.toNat < 2 ^ 47)
    (hold : Holding link j.pl.vm w.a.sp m) (start : s.mem = m) (place : off = 1095 ∨ off = 1157)
    (run : Runs (step + word off) (w.a.sp - word 248) w.g u)
    (bad : u.regs 0 ≠ 0) : Served j.p lib (Broke j w link s) u := by
  have wide : GoSpent j.H w.a.sp (stretchWords j w) cost m u.mem := turn_spent h.spent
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
  refine Served.block (declines h.kept code.step user (by decide) place run bad)
    fun t ⟨run1, r3, mem1⟩ => ?_
  rw [show w.a.sp - word 248 + word 256 = w.a.sp + 8 by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at run1
  rw [← mem1] at loop link1
  refine Served.block (Rounds.stops loop.2.2 loop.1 run1 (by rwa [r3]) area
    (by rwa [link1])) fun t ⟨run2, r0, mem2⟩ => .done ⟨?_, by rw [r0, r3]; exact bad, cost, ?_⟩
  · rwa [link1, up] at run2
  · rw [mem2, mem1, start]
    exact wide

end Between

end BtcLean.Impl.ISA.X86.WitnessTurn
