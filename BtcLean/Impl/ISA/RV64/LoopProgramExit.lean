import BtcLean.Impl.ISA.RV64.LoopProgramGiven
import BtcLean.Impl.ISA.RV64.LoopStowedExit
import BtcLean.Impl.ISA.RV64.LoopTested
import BtcLean.Impl.ISA.RV64.LoopVerifiesLong
import BtcLean.Impl.ISA.RV64.LoopWidens

/-!
  # A version-zero witness program in btcd's loop on RV64

  This module joins the steps from the end of the script that leaves the witness program
  to the return of the loop.

  Checked claims:
  * The loop returns nil if and only if that script leaves a true item on top, the program
    fits the witness, and the witness script leaves exactly one item, which is true. The witness
    may have any number of items.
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
  {i n room cap cost e depth fee turn copy count more d rate : Nat}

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

/-- From the return of verifyWitnessProgram to the return of the loop, for a script that starts
within the limit. -/
private theorem verified_exits {J : Word → Prop} {arr text : Word} {size : Nat}
    {script : List UInt8} {rest : List Item} (N : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (step : arr.toNat % 8 = 0 → StepNeeds (j.witness arr text size script) lib)
    (free : Spare j w cap m) (h : Ready (j.under 256) w m) (top : 48 ≤ w.a.top)
    (closed : w.st.conditions = [])
    (kind : (j.pl.count = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      j.pl.count = 3)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (D : Verified j w (btcdRV64ExecuteLoopBase + word 40) link j.pl.count cap cost J arr text size
      script rest m heap) (parsed : Spend.Parses script)
    (rich : script.length * j.fee + 3 * j.H.charge 24 + cost ≤ w.spare)
    (good : r 10 = 0) (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) :
    Served j.p lib (Over j w link (spareRows j.pl cap ++ stretchWords j w)
      (Clean (evalList (segwit j.ctx) [script] (rest.map Item.bytes))) m)
      ⟨btcdRV64EngineStepBase + word 768, r, heap⟩ := by
  have M := D.passing
  obtain ⟨read, _, align⟩ := M.frames.spans
  refine Served.block (Stepping.program_passes M.frames.step.2.2 M.frames.step.1 good read
    align stack M.keeps.2.2) fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, self4, mem4⟩ => ?_
  dsimp only at pc4 sp4 g4 self4 mem4
  subst pc4 mem4
  refine Served.block (D.begins free.extra N (by omega) closed (v := .witnessV0)
    (c := j.ctx.checker) (weight := 0) (extra := j.extra) (steady := j.steady) (fun _ => mode)
    (fun _ _ => id) nofun trivial
    (j.steady _ _ _ _ h.extra fun x mem => ⟨.inl mem, M.same x mem⟩) parsed
    (spare := 3 * j.H.charge 24)
    (by rwa [Job.hoard_other (by change Script.SigVersion.witnessV0 ≠ _; decide)]) self4 sp4
    (g4.trans thread))
    fun t ⟨begun, _, spent⟩ => ?_
  obtain ⟨same, _, _, fields⟩ := h.spread free.extra spent
  exact (begun.exits h.area.1 (fun _ _ => id) spent (fun _ => step D.entry.1)
    N C top (kind.imp (fun one => ⟨by omega, one.2⟩) fun one => by omega) le_rfl
    fun heap one two => rules_clean h.holds.engine (fun x mem => (one x (.inl mem)).trans
      (same x mem)) (fun x mem => (two x mem).trans (fields x mem)) mode).mono
    fun u L => L.wider (fun q mem => (List.mem_append.mp mem).elim id nofun)
      (clean_last (segwit j.ctx) script _)

/-- The same for a script that starts with more than 1,000 items. -/
private theorem stowed_exits {J : Word → Prop} {arr text main : Word} {size rows : Nat}
    {script : List UInt8} {rest : List Item} (N : EndNeeds j lib S)
    (L : LongNeeds j lib e depth fee d rate) (F : Freed j w)
    (free : Spare j w cap m) (h : Ready (j.under 256) w m) (top : 48 ≤ w.a.top)
    (closed : w.st.conditions = [])
    (kind : (j.pl.count = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      j.pl.count = 3)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (many : 1000 < rest.length) (small : script.length ≤ 10000)
    (D : Stowed j w (btcdRV64ExecuteLoopBase + word 40) link cap cost J arr text size script rest
      main rows m heap) (parsed : Spend.Parses script)
    (rich : cost + (script.length * j.fee + (3 * j.H.charge 24 +
      (j.fee + (4 * rest.length + 2007) * rate))) ≤ j.H.room m)
    (good : r 10 = 0) (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) :
    Served j.p lib (Over j w link ((j.pl.vm + 288, 24) :: (spareRows j.pl cap ++ stretchWords j w))
      (Clean (evalList (segwit j.ctx) [script] (rest.map Item.bytes))) m)
      ⟨btcdRV64EngineStepBase + word 768, r, heap⟩ := by
  have frames := D.frames free.extra F N.code (by omega)
  obtain ⟨read, _, align⟩ := frames.spans
  refine Served.block (Stepping.program_passes frames.step.2.2 frames.step.1 good read
    align stack D.keeps.2.2) fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, self4, mem4⟩ => ?_
  dsimp only at pc4 sp4 g4 self4 mem4
  subst pc4 mem4
  have long : (2 * rows + 1) * rate ≤ (4 * rest.length + 2007) * rate :=
    Nat.mul_le_mul_right _ (by have := D.room.2; omega)
  refine Served.block (D.begins free.extra F N (by omega) closed mode parsed many rich self4 sp4
    (g4.trans thread)) fun t H => ?_
  refine H.exits L N h free.extra F D.entry.1 small kind mode top (Nat.le_add_right _ _)
    ?_ D.room.1 ?_
  · have : 3 * j.H.charge 24 + (j.fee + (4 * rest.length + 2007) * rate) ≤ j.H.room t.mem := H.2.1
    omega
  · intro x hit
    rcases D.place with ⟨rfl, rfl⟩ | new
    · exact .inr hit
    · obtain ⟨k, lt, rfl⟩ := Hits.offset (r := (main, 24 * rows)) hit
      exact .inl (new.free k lt)

/-- The heap for the witness script and for the steps around it. -/
def programBudget (j : Job) (turn copy : Nat) : Nat :=
  10000 * j.fee + 3 * j.H.charge 24 + (3 * j.H.charge 24 + verifyPrice j.H turn copy)

/-- From the end of the script that leaves the program to the return of the loop. -/
theorem program_exits (N : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (Q : VerifyNeeds j lib e depth fee turn copy)
    (steps : ∀ arr text size script, arr.toNat % 8 = 0 → script.length ≤ 10000 →
      StepNeeds (j.witness arr text size script) lib)
    (A : ProgramGiven j lib w i prog program wit items room cap e depth fee more m)
    (h : Ready (j.under 256) w m) (top : 48 ≤ w.a.top) (closed : w.st.conditions = [])
    (last : j.pl.count = j.pl.index + 1) (tap : j.pl.tap = 0)
    (kind : (j.pl.index = 1 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      (j.pl.index = 2 ∧ readLE m (j.pl.vm + 82) 1 ≠ 0))
    (rich : programBudget j turn copy + more ≤ w.spare)
    (stack : r 2 = w.a.sp - word 256) (thread : r 27 = w.g) (self : r 5 = j.pl.vm)
    (keeps : Keeps (btcdRV64ExecuteLoopBase + word 40) j.pl.vm w.a.sp m)
    (hold : Holding link j.pl.vm w.a.sp m) :
    Served j.p lib (Over j w link
      ((headWords j.pl items.length ++ spareRows j.pl cap) ++ stretchWords j w)
      (ProgramRule j.ctx program (items.map Item.bytes).reverse w.st.stack) m)
      ⟨btcdRV64EngineStepBase + word 272, r, m⟩ := by
  obtain ⟨⟨V, P, free⟩, long⟩ := A
  unfold programBudget at rich
  have three : 3 * j.H.charge 24 = j.H.charge 24 + (j.H.charge 24 + j.H.charge 24) := by omega
  have some : readLE m (j.pl.vm + 392) 8 ≠ 0 := by rw [P.1]; exact V.some.1
  have enough : w.spare ≤ j.H.room m := by
    have : _ + w.spare ≤ j.H.room m := h.enough
    omega
  have rows : ∀ q ∈ spareRows j.pl cap ++ stretchWords j w,
      q ∈ (headWords j.pl items.length ++ spareRows j.pl cap) ++ stretchWords j w := fun q one =>
    (List.mem_append.mp one).elim (fun one => List.mem_append_left _ (List.mem_append_right _ one))
      (List.mem_append_right _)
  have wide : ∀ q ∈ spareRows j.pl cap ++ turnWords j.pl,
      q ∈ (headWords j.pl items.length ++ spareRows j.pl cap) ++ stretchWords j w := fun q one =>
    rows q ((List.mem_append.mp one).elim (List.mem_append_left _) fun one =>
      List.mem_append_right _ (turn_stretch one))
  have kind' : (j.pl.count = 2 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) ∨
      j.pl.count = 3 := kind.imp (fun one => ⟨by omega, one.2⟩) fun one => by omega
  refine (tests N C h (by omega) closed last tap ⟨kind.imp (fun one => ⟨one.1, one.2 _ _ h.extra⟩)
    id, some⟩ (by omega) stack thread self keeps hold).bind fun ⟨pc1, r1, m1⟩ out => ?_
  rcases out with ⟨no, broke⟩ | ⟨yes, pc1, sp1, g1, zero, M, listed, its, _, few, held⟩
  · exact .done (broke.wider (fun q one => wide q (List.mem_append_right _ one))
      (iff_of_false id fun yes => no yes.1))
  dsimp only at pc1 sp1 g1 zero M listed held
  subst pc1
  have V1 := V.steady fun x mem => ⟨mem, M.same x mem⟩
  refine Served.block (M.reads V1.sliced zero sp1 g1)
    fun ⟨_, r2, m2⟩ ⟨pc2, ret, sp2, g2, a0, a1, a2, a3, mem2⟩ => ?_
  dsimp only at pc2 ret sp2 g2 a0 a1 a2 a3 mem2
  subst pc2 mem2
  have left := M.spent.grown.room
  have mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0 :=
    ⟨tap, some, P.2.2⟩
  have rule {script : List UInt8} {rest : List Item}
      (starts : Starts program (items.map Item.bytes).reverse script (rest.map Item.bytes)) :
      Clean (evalList (segwit j.ctx) [script] (rest.map Item.bytes)) ↔
        ProgramRule j.ctx program (items.map Item.bytes).reverse w.st.stack :=
    ⟨fun clean => ⟨yes, script, _, starts, clean⟩, fun ⟨_, script', stack', starts', clean⟩ => by
      obtain ⟨rfl, rfl⟩ := starts.unique starts'
      exact clean⟩
  have none_ (none : ∀ script stack, ¬Starts program (items.map Item.bytes).reverse script stack) :
      ¬ProgramRule j.ctx program (items.map Item.bytes).reverse w.st.stack :=
    fun ⟨_, script, stack, starts, _⟩ => none script stack starts
  have price {script : List UInt8} {stack : List (List UInt8)}
      (starts : Starts program (items.map Item.bytes).reverse script stack) :
      script.length * j.fee ≤ 10000 * j.fee := Nat.mul_le_mul_right _ starts.2.1
  by_cases fits : items.length ≤ 1001
  · refine (M.verifies free listed Q ⟨V1, fits⟩ P (N.version _ _ M.extra) held.1 few top
      (by omega) ret sp2 g2 ⟨a0, a1, a2, a3⟩).bind fun ⟨pc3, r3, m3⟩ ⟨pc3, sp3, g3, out⟩ => ?_
    dsimp only at pc3 sp3 g3 out
    subst pc3
    rcases out with ⟨bad, none, M3⟩ | ⟨good, J, arr, text, size, script, rest, starts, D⟩
    · have down : (w.a.sp - word 256).toNat % 8 = 0 := M3.frames.spans.2.2
      exact (M3.breaks N (r := r3) (Stepping.program_fails M3.frames.step.2.2 M3.frames.step.1 bad
        sp3 M3.keeps.1 (slot_first 8 M3.frames.spans.1 down (by decide) (by decide)))
        g3 bad).mono fun t broke => broke.wider wide (iff_of_false id (none_ none))
    · have := price starts
      exact (verified_exits N C (fun lined => steps arr text size script lined starts.2.1) free h
        top closed kind' mode D starts.2.2.1 (by omega) good sp3 g3).mono
          fun u L => L.wider rows (rule starts)
  obtain ⟨d, rate, ⟨L, W, thin, F⟩, more_⟩ := long (Nat.lt_of_not_le fits)
  unfold longBudget at more_
  have head : headWords j.pl items.length = [(j.pl.vm + 288, 24)] := ite_eq_right fits
  have cost_ : longVerifyPrice j.H turn copy rate items.length =
    verifyPrice j.H turn copy + (4 * items.length + 1) * rate := rfl
  refine (M.verifies_any free listed Q F L.toCrossNeeds V1
    (W.kept fun x mem => ⟨mem, M.same x mem.1⟩) thin P (N.version _ _ M.extra) held.1 few top
    (by omega) ret sp2 g2 ⟨a0, a1, a2, a3⟩).bind
    fun ⟨pc3, r3, m3⟩ ⟨pc3, sp3, g3, out⟩ => ?_
  dsimp only at pc3 sp3 g3 out
  subst pc3
  rcases out with ⟨bad, none, spent⟩ | ⟨good, ⟨J, arr, text, size, script, rest, starts, D⟩ |
    ⟨J, arr, text, size, script, rest, main, rows, many, less, starts, D⟩⟩
  · exact (M.late_breaks F free.extra N spent sp3 g3 bad).mono fun t broke => broke.wider
      (fun _ => head ▸ id) (iff_of_false id (none_ none))
  · have := price starts
    exact (verified_exits N C (fun lined => steps arr text size script lined starts.2.1) free h top
      closed kind' mode D starts.2.2.1 (by omega) good sp3 g3).mono
        fun u L => L.wider rows (rule starts)
  · have := price starts
    have first : (4 * rest.length + 2007) * rate ≤ (4 * items.length + 2007) * rate :=
      Nat.mul_le_mul_right _ (by omega)
    exact (stowed_exits N L F free h top closed kind' mode many starts.2.1 D starts.2.2.1 (by omega)
      good sp3 g3).mono fun u L => L.wider (fun _ => head ▸ id) (rule starts)

end BtcLean.Impl.ISA.RV64.Loop
