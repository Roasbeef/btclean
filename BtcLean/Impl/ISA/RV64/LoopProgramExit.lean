import BtcLean.Impl.ISA.LoopProgramRule
import BtcLean.Impl.ISA.RV64.LoopTested
import BtcLean.Impl.ISA.RV64.LoopVerifies
import BtcLean.Impl.ISA.RV64.LoopWitnessExit

/-!
  # A version-zero witness program in btcd's loop on RV64

  This module joins the steps from the end of the script that leaves the witness program
  to the return of the loop.

  Checked claims:
  * The loop returns nil if and only if that script leaves a true item on top, the program
    fits the witness, and the witness script leaves exactly one item, which is true.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Spend (TxRead.count TxRead.entry)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link back prog wit : Word}
  {program : List UInt8} {items : List Item} {S : Scripts} {r : Nat → Word}
  {i n room cap cost e depth fee turn copy count : Nat}

/-- Step reads the witness of the input and calls verifyWitnessProgram. -/
theorem Passing.reads (h : Passing j w back link n (turnWords j.pl) cost m heap)
    (V : InputSlice j.p j.pl.vm i wit count room w.I heap)
    (good : r 10 = 0) (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase + word 722, r, heap⟩ fun t =>
      t.pc = btcdRV64VerifyWitnessProgramBase ∧
        t.regs 1 = btcdRV64EngineStepBase + word 768 ∧ t.regs 2 = w.a.sp - word 256 ∧
        t.regs 27 = w.g ∧ t.regs 10 = j.pl.vm ∧ t.regs 11 = wit ∧
        t.regs 12 = word count ∧ t.regs 13 = word room ∧ t.mem = heap := by
  obtain ⟨read, _, align⟩ := h.frames.spans
  have eight : j.pl.vm + 8 + 8 = j.pl.vm + 16 := by rw [BitVec.add_assoc]; rfl
  have lt : i < TxRead.count heap (j.pl.vm + 8 + 8) := by rw [eight]; exact V.index.2.2
  have table := V.tx.ins.field (8 * i) 8 (by omega)
  have even := V.lined.input i lt
  have pointers := V.lined.ins
  have record := V.tx.input i lt
  rw [eight] at table even pointers record
  have many : (readLE heap (j.pl.vm + 24) 8).toNat = TxRead.count heap (j.pl.vm + 16) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  refine Stepping.arrives (Stepping.program_asks (table := readLE heap (j.pl.vm + 16) 8)
    (row := TxRead.entry heap (j.pl.vm + 16) i) h.frames.step.2.2 h.frames.step.1 good read align
    stack h.keeps.2.2 h.frames.engine.1 h.frames.engine.2.2 many V.index.2.1 V.index.2.2 rfl
    (slot_first 8 (table.mono fun _ s => s.1) ?_ (by decide) (by decide)) rfl
    (record.mono fun _ s => s.1) even V.slice)
    fun t ⟨pc, link, sp, g, one, two, three, four, mem⟩ =>
      ⟨t, .refl, pc, link, sp, g.trans thread, one, two, three, four, mem⟩
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- From the end of the script that leaves the program to the return of the loop. -/
theorem program_exits (N : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (Q : VerifyNeeds j lib e depth fee turn copy)
    (steps : ∀ arr text size script, arr.toNat % 8 = 0 → script.length ≤ 10000 →
      StepNeeds (j.witness arr text size script) lib)
    (V : WitnessInput j.p j.pl.vm i prog program wit items room w.I m)
    (P : Programs j.pl.vm prog program.length m) (free : Spare j w cap m)
    (h : Ready (j.under 256) w m) (top : 48 ≤ w.a.top) (closed : w.st.conditions = [])
    (last : j.pl.count = j.pl.index + 1) (tap : j.pl.tap = 0)
    (kind : (j.pl.index = 1 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      (j.pl.index = 2 ∧ readLE m (j.pl.vm + 82) 1 ≠ 0))
    (rich : 10000 * j.fee + 3 * j.H.charge 24 + (3 * j.H.charge 24 + verifyPrice j.H turn copy) ≤
      w.spare)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (self : r 5 = j.pl.vm)
    (keeps : Keeps (btcdRV64ExecuteLoopBase + word 40) j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (Over j w link (spareRows j.pl cap ++ stretchWords j w)
      (ProgramRule j.ctx program (items.map Item.bytes).reverse w.st.stack) m)
      ⟨btcdRV64EngineStepBase + word 272, r, m⟩ := by
  have three : 3 * j.H.charge 24 = j.H.charge 24 + (j.H.charge 24 + j.H.charge 24) := by omega
  have some : readLE m (j.pl.vm + 392) 8 ≠ 0 := by rw [P.1]; exact V.some.1
  have enough : w.spare ≤ j.H.room m := by
    have : _ + w.spare ≤ j.H.room m := h.enough
    omega
  have more : ∀ q ∈ spareRows j.pl cap ++ turnWords j.pl,
      q ∈ spareRows j.pl cap ++ stretchWords j w := fun q one =>
    (List.mem_append.mp one).elim (List.mem_append_left _) fun one =>
      List.mem_append_right _ (turn_stretch one)
  refine (tests N C h (by omega) closed last tap ⟨kind.imp (fun one => ⟨one.1, one.2 _ _ h.extra⟩)
    id, some⟩ (by omega) stack thread self keeps hold).bind fun ⟨pc1, r1, m1⟩ out => ?_
  rcases out with ⟨no, broke⟩ | ⟨yes, pc1, sp1, g1, zero, M, listed, its, _, few, held⟩
  · exact .done (broke.wider (fun q one => List.mem_append_right _ (turn_stretch one))
      (iff_of_false id fun yes => no yes.1))
  dsimp only at pc1 sp1 g1 zero M listed held
  subst pc1
  have V1 := V.steady fun x mem => ⟨mem, M.same x mem⟩
  refine Served.block (M.reads V1.sliced zero sp1 g1)
    fun ⟨_, r2, m2⟩ ⟨pc2, ret, sp2, g2, a0, a1, a2, a3, mem2⟩ => ?_
  dsimp only at pc2 ret sp2 g2 a0 a1 a2 a3 mem2
  subst pc2 mem2
  refine (M.verifies free listed Q V1 P (N.version _ _ M.extra) held.1 few top (by
      have := M.spent.grown.room
      omega) ret sp2 g2 ⟨a0, a1, a2, a3⟩).bind
    fun ⟨pc3, r3, m3⟩ ⟨pc3, sp3, g3, out⟩ => ?_
  dsimp only at pc3 sp3 g3 out
  subst pc3
  rcases out with ⟨bad, none, M3⟩ | ⟨good, J, arr, text, size, script, rest, starts, D⟩
  · have down : (w.a.sp - word 256).toNat % 8 = 0 := M3.frames.spans.2.2
    exact (M3.breaks N (r := r3) (Stepping.program_fails M3.frames.step.2.2 M3.frames.step.1 bad
      sp3 M3.keeps.1 (slot_first 8 M3.frames.spans.1 down (by decide) (by decide)))
      g3 bad).mono fun t broke => broke.wider more
        (iff_of_false id fun ⟨_, script, stack, starts, _⟩ => none script stack starts)
  have M3 := D.passing
  obtain ⟨read3, _, align3⟩ := M3.frames.spans
  refine Served.block (Stepping.program_passes M3.frames.step.2.2 M3.frames.step.1 good read3
    align3 sp3 M3.keeps.2.2) fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, self4, mem4⟩ => ?_
  dsimp only at pc4 sp4 g4 self4 mem4
  subst pc4 mem4
  have mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0 :=
    ⟨tap, some, P.2.2⟩
  have price : script.length * j.fee ≤ 10000 * j.fee := Nat.mul_le_mul_right _ starts.2.1
  have D3 := D.passing
  refine Served.block (D.begins free.extra N (by omega) closed (v := .witnessV0)
    (c := j.ctx.checker) (weight := 0) (extra := j.extra) (steady := j.steady) (fun _ => mode)
    (fun _ _ => id) nofun trivial
    (j.steady _ _ _ _ h.extra fun x mem => ⟨.inl mem, D3.same x mem⟩) starts.2.2.1
    (spare := 3 * j.H.charge 24) (by omega) self4 sp4 (g4.trans g3))
    fun t ⟨begun, _, spent⟩ => ?_
  obtain ⟨same, _, _, fields⟩ := h.spread free.extra spent
  refine (begun.exits h.area.1 (fun _ _ => id) spent
    (fun _ => steps arr text size script D.entry.1 starts.2.1)
    N C top (kind.imp (fun one => ⟨by omega, one.2⟩) fun one => by omega) le_rfl
    fun heap one two => rules_clean h.holds.engine (fun x mem => (one x (.inl mem)).trans
      (same x mem)) (fun x mem => (two x mem).trans (fields x mem)) mode).mono
    fun u L => L.wider (fun q mem => (List.mem_append.mp mem).elim id nofun)
      ((clean_last (segwit j.ctx) script _).trans ⟨fun clean => ⟨yes, script, _, starts, clean⟩,
        fun ⟨_, script', stack', starts', clean⟩ => ?_⟩)
  obtain ⟨rfl, rfl⟩ := starts.unique starts'
  exact clean

end BtcLean.Impl.ISA.RV64.Loop
