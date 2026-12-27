import BtcLean.Impl.ISA.RV64.LoopLaterCall
import BtcLean.Impl.ISA.RV64.LoopProgramExit

/-!
  # A witness program of a later version in btcd's loop on RV64

  This module joins the steps from the end of the script that leaves the witness program
  to the return of the loop. The program starts no script, so the engine is done after it.

  Checked claims:
  * The loop returns nil if and only if the program is a true item.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.WitnessStart (AcceptCode)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The heap for the steps after the script that leaves the program. -/
def laterBudget (H : GoHeap) : Nat :=
  3 * H.charge 24 + H.charge 24 + 2 * H.charge 24

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link prog wit : Word}
  {program : List UInt8} {items : List Item} {S : Scripts} {r : Nat → Word}
  {i n count room cost : Nat} {nested : Bool}

/-- With no more script the engine is done. -/
theorem Passing.halts (h : Passing j w (btcdRV64ExecuteLoopBase + word 40) link j.pl.count
      (turnWords j.pl) cost m heap)
    (N : EndNeeds j lib S) (scripts : readLE heap (j.pl.vm + 136) 8 = word j.pl.count)
    (st : Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main j.pl.rows items)
    (few : items.length ≤ 1000)
    (self : r 5 = j.pl.vm) (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase + word 814, r, heap⟩ fun t =>
      Halted j w link items m t ∧ GoSpent j.H w.a.sp (turnWords j.pl) cost m t.mem ∧
        GoSpent j.H w.a.sp (lastWords j.pl.vm) 0 heap t.mem := by
  have F := h.frames
  have own : ∀ q ∈ lastWords j.pl.vm, GoOwned j.p j.H w.a w.I q.1 q.2 heap :=
    fun q mem => (h.ready.last_own q mem).after h.spent.grown
  have size62 : j.pl.count < 2 ^ 62 := by have := N.few; omega
  refine Stepping.arrives (tail (S := S) (n := j.pl.count) (k := j.pl.count)
    (table := readLE heap (j.pl.vm + 128) 8) F self stack thread h.index scripts
    ⟨size62, size62⟩ rfl (N.version _ _ h.extra) (fun i ge lt => absurd lt (by omega))
    (own _ (.head _)) (own _ (.tail _ (.head _))) h.keeps) fun ⟨pc, r2, m2⟩ T => ?_
  have stop : nextIndex S j.pl.count j.pl.count = j.pl.count :=
    ite_eq_right fun yes => Nat.lt_irrefl _ yes.1
  rw [stop] at T
  have spent := T.spent F own
  have pc1 : pc = _ := T.pc
  rw [show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc1
  subst pc1
  have total : GoSpent j.H w.a.sp (turnWords j.pl) cost m m2 :=
    (h.spent.trans (advance_turn (last_advance spent))).weaken (Nat.add_zero _).le
  exact ⟨_, .refl, ⟨rfl, T.stack, T.thread,
    ⟨T.reply.1.trans (ite_eq_right (Nat.lt_irrefl _)), T.reply.2⟩, T.hold F h.keeps h.hold,
    h.ready, ⟨_, total⟩,
    ⟨_, _, T.index, (T.low F 136 (by decide)).trans scripts, le_rfl, size62⟩,
    h.main_kept spent st, few⟩, total, spent⟩

/-- From the end of the script that leaves the program to the return of the loop. -/
theorem later_exits (N : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (L : ∀ v m, j.extra v.I m → AcceptCode (ground j v m) lib) (deep : 424 ≤ j.need)
    (A : LaterInput j.p j.pl.vm i prog program n wit count room w.I m)
    (U : Unstarted j.ctx.flags n program nested) (small : n ≤ 16 ∧ program.length ≤ 40)
    (left : w.st.stack = [program, [UInt8.ofNat n]])
    (h : Ready (j.under 256) w m) (top : 48 ≤ w.a.top) (closed : w.st.conditions = [])
    (last : j.pl.count = j.pl.index + 1) (tap : j.pl.tap = 0)
    (kind : (j.pl.index = 1 ∧ readLE m (j.pl.vm + 82) 1 = 0) ∨
      (j.pl.index = 2 ∧ readLE m (j.pl.vm + 82) 1 ≠ 0))
    (mark : nested = true → j.pl.index = 2) (rich : laterBudget j.H ≤ w.spare)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (self : r 5 = j.pl.vm)
    (keeps : Keeps (btcdRV64ExecuteLoopBase + word 40) j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (Over j w link (turnWords j.pl) (Script.castToBool program = true) m)
      ⟨btcdRV64EngineStepBase + word 272, r, m⟩ := by
  unfold laterBudget at rich
  have deep' : j.need + 256 ≤ w.a.depth := h.area.1
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have enough : w.spare ≤ j.H.room m := by
    have : _ + w.spare ≤ j.H.room m := h.enough
    omega
  have some : readLE m (j.pl.vm + 392) 8 ≠ 0 := by rw [A.fields.1]; exact A.program.1
  have verdict : TopTrue false w.st.stack ↔ Script.castToBool program = true := by
    rw [left]
    simp [TopTrue]
  refine (tests N C h (by omega) closed last tap ⟨kind, some⟩ (by omega) stack thread self keeps
    hold).bind fun ⟨pc1, r1, m1⟩ out => ?_
  rcases out with ⟨no, broke⟩ | ⟨yes, pc1, sp1, g1, zero, M, listed, its, eq, few, held⟩
  · exact .done (broke.wider (fun _ => id) (iff_of_false id fun yes => no (verdict.mpr yes)))
  dsimp only at pc1 sp1 g1 zero M listed held
  subst pc1
  obtain ⟨x, rfl, one⟩ : ∃ x, its = [x] ∧ x.bytes = [UInt8.ofNat n] := by
    rw [left] at eq
    exact List.map_eq_singleton_iff.mp eq
  have A1 := A.steady e.read.1 (fun y mem => ⟨mem, M.same y mem⟩) fun y hit =>
    M.fields y (Part.head (a := j.pl.vm + 384) (k := 32) (n := 48) (by decide) _ hit)
  refine Served.block (M.reads A1.input zero sp1 g1)
    fun ⟨_, r2, m2⟩ ⟨pc2, ret, sp2, g2, a0, a1, a2, a3, mem2⟩ => ?_
  dsimp only at pc2 ret sp2 g2 a0 a1 a2 a3 mem2
  subst pc2 mem2
  have byte : readLE m2 (j.pl.vm + 82) 1 = readLE m (j.pl.vm + 82) 1 :=
    Taproot.read_kept M.same ((e.fixed (j.pl.vm, 128) (.head _)).field 82 1
      (show 82 + 1 ≤ 128 by decide))
  have asked := M.later L deep A1 U small (fun yes => by
    rw [byte]
    rcases kind with ⟨first, _⟩ | ⟨_, some⟩
    · have := mark yes
      omega
    · exact some) held one (by
      have := M.spent.grown.room
      omega)
  refine (M.accepts asked deep ret sp2 g2 ⟨a0, a1, a2, a3⟩).bind
    fun ⟨pc3, r3, m3⟩ ⟨pc3, sp3, g3, good, M3, head, held3⟩ => ?_
  dsimp only at pc3 sp3 g3 good M3 head held3
  subst pc3
  obtain ⟨read3, _, align3⟩ := M3.frames.spans
  refine Served.block (Stepping.program_passes M3.frames.step.2.2 M3.frames.step.1 good read3
    align3 sp3 M3.keeps.2.2) fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, self4, mem4⟩ => ?_
  dsimp only at pc4 sp4 g4 self4 mem4
  subst pc4 mem4
  have scripts : readLE m4 (j.pl.vm + 136) 8 = word j.pl.count := by
    have := read_part (fun y hit => (head y hit).trans (listed y hit))
      (e.read.field 128 24 (by decide)).1 (off := 8) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans e.scripts.2
  refine Served.block (M3.halts N scripts held3 (by simp) self4 sp4 (g4.trans g3))
    fun t ⟨done, turn, _⟩ => ?_
  have kept := (h.stretch (turn_spent turn)).1
  have others := (h.turn_kept turn).2
  have two : j.H.room m ≤ j.H.room t.mem + _ := turn.grown.room
  have final : TopTrue false ([x].map Item.bytes) := by
    have all : ∀ k : Nat, k ≤ 16 → k ≠ 0 → Script.castToBool [UInt8.ofNat k] = true := by
      decide +kernel
    simpa [TopTrue, one] using all n small.1 U.1
  refine (done.leaves (clean := false) N.loop C top (by omega) (by omega)
    fun heap one two => ?_).mono fun u L =>
      L.wider (fun _ => id) (iff_of_true final (verdict.mp yes))
  exact rules_base e (fun y mem => (one y mem).trans (kept y mem))
    (fun y hit => (two y hit).trans (others y hit)) tap (.inr fun zero => U.1 (by
      have := congrArg BitVec.toNat (A.fields.2.2.symm.trans zero)
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this))

end BtcLean.Impl.ISA.RV64.Loop
