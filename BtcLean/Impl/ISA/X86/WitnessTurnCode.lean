import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.X86.LoopNextCode
import BtcLean.Impl.ISA.X86.PayToHashTail
import BtcLean.Impl.ISA.X86.WitnessTurnView

/-!
  # The code of Step for a version-zero witness program on x86-64

  After the script with the witness program Step counts the script and calls
  CheckErrorCondition. Then it calls verifyWitnessProgram with the witness of the
  input.

  Checked claims:
  * Each block does what this module says.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine movedWords)
open BtcLean.Impl.ISA.X86.PayToHash.Tail (Held)

set_option maxRecDepth 65536

/-- The linked address of Step. -/
abbrev step : Word := btcdAMD64EngineStepBase

variable {p : Permissions} {H : GoHeap} {L : Layout} {l : Fields} {sp g vm main back : Word}
  {depth cost off : Nat} {rs : List (Word × Nat)} {I : Word → Prop} {start first : Memory}
  {s : State} {v : View} {o : Nat → Word}

/-- After an output script with a witness program Step asks for the check of the top
item. -/
theorem output_check (F : Held L vm l) (b : Stage p H L rs sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (code : Linked p I start (step, btcdAMD64EngineStep)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (step + word 453) sp g s) (index : v.index = 1) (mark : v.mark = 0)
    (some' : v.data ≠ 0) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H L rs sp g depth I start first l cost m ∧
      Engine p H ⟨sp, depth, L.top⟩ I m vm main
        (({ v with ordinal := 0, counted := 0, index := 2 } : View).fields main) ∧
      Enters btcdAMD64CheckErrorConditionBase (step + word 1095) sp g m u ∧ u.regs 0 = vm ∧
        u.regs 3 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [F.engine k]
  refine ⟨k.get user 256 8 F.top, ?_⟩
  refine e.write user mine b code 376 8 (({ v with counted := 0 } : View).fields main) rfl
    rfl (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run []
  refine e.write user mine b code 160 8 (({ v with counted := 0, ordinal := 0 } : View).fields
    main) rfl
    rfl (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run [(field% e 152 8 (word v.index)).trans (congrArg word index)]
  refine ⟨e.get user 152 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run []
  go_step text run [(field% e 82 1 (v.mark)).trans mark]
  refine ⟨e.get user 82 1 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  go_step text run [field% e 392 8 (v.data)]
  refine ⟨e.get user 392 8 (by decide), ?_⟩
  rw [ite_eq_left (by simpa using some')]
  go_step text run []
  refine e.write user mine b code 152 8
    (({ v with ordinal := 0, counted := 0, index := 2 } : View).fields main) rfl rfl (by decide)
    (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run []
  exact ⟨b.kept.below user deep, by dsimp only; decide, _, .refl, _,
    b, e, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- So it does after the redeem script of a P2SH input. -/
theorem redeem_check (F : Held L vm l) (b : Stage p H L rs sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (code : Linked p I start (step, btcdAMD64EngineStep)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (step + word 453) sp g s) (index : v.index = 2) (mark : v.mark = 1)
    (some' : v.data ≠ 0) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H L rs sp g depth I start first l cost m ∧
      Engine p H ⟨sp, depth, L.top⟩ I m vm main
        (({ v with ordinal := 0, counted := 0, index := 3 } : View).fields main) ∧
      Enters btcdAMD64CheckErrorConditionBase (step + word 1095) sp g m u ∧ u.regs 0 = vm ∧
        u.regs 3 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [F.engine k]
  refine ⟨k.get user 256 8 F.top, ?_⟩
  refine e.write user mine b code 376 8 (({ v with counted := 0 } : View).fields main) rfl
    rfl (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run []
  refine e.write user mine b code 160 8 (({ v with counted := 0, ordinal := 0 } : View).fields
    main) rfl
    rfl (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run [(field% e 152 8 (word v.index)).trans (congrArg word index)]
  refine ⟨e.get user 152 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run []
  go_step text run []
  go_step text run [field% e 392 8 (v.data)]
  refine ⟨e.get user 392 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some')]
  go_step text run [(field% e 82 1 (v.mark)).trans mark]
  refine ⟨e.get user 82 1 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  refine e.write user mine b code 152 8
    (({ v with ordinal := 0, counted := 0, index := 3 } : View).fields main) rfl rfl (by decide)
    (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run []
  exact ⟨b.kept.below user deep, by dsimp only; decide, _, .refl, _,
    b, e, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- After the script that leaves a witness program Step asks for the check of the top
item. -/
theorem asks_check (F : Held L vm l) (b : Stage p H L rs sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (code : Linked p I start (step, btcdAMD64EngineStep)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (step + word 453) sp g s) (place : Precedes v.index v.count v.mark)
    (some' : v.data ≠ 0) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H L rs sp g depth I start first l cost m ∧
      Engine p H ⟨sp, depth, L.top⟩ I m vm main
        (({ v with ordinal := 0, counted := 0, index := v.count } : View).fields main) ∧
      Enters btcdAMD64CheckErrorConditionBase (step + word 1095) sp g m u ∧ u.regs 0 = vm ∧
        u.regs 3 = 0 := by
  rcases place with ⟨one, two, zero⟩ | ⟨two, three, one⟩
  · simpa only [two] using output_check F b e mine code user deep run one zero some'
  · simpa only [three] using redeem_check F b e mine code user deep run two one some'

/-- If the item is true, Step loads the witness of the input and calls
verifyWitnessProgram. -/
theorem asks_start {entry wit cap : Word} {count : Nat} (F : Held L vm l)
    (h : Kept p H L sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (code : Linked p I start (step, btcdAMD64EngineStep)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (step + word 1095) sp g s) (r0 : s.regs 0 = 0)
    (inside : v.input < v.size ∧ v.size < 2 ^ 62)
    (slot : Span p.readable (v.inputs + word (8 * v.input)) 8 ∧
      readLE s.mem (v.inputs + word (8 * v.input)) 8 = entry)
    (record : Span p.readable (entry + 64) 24 ∧
      SliceAt s.mem (entry + 64) wit (word count) cap) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64VerifyWitnessProgramBase (step + word 1157) sp g s.mem u ∧ u.regs 0 = vm ∧
        u.regs 3 = wit ∧ u.regs 1 = word count ∧ u.regs 7 = cap := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have scaled : word v.input <<< 3 = word (8 * v.input) := by
    simp only [word]
    bv_omega
  have at_ (off : Nat) : entry + 64 + word off = entry + word (64 + off) := by
    rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have part (off : Nat) (le : off + 8 ≤ 24) : UserSpan p.readable (entry + word (64 + off)) 8 := by
    have := (user.read record.1).field off 8 le
    rwa [at_] at this
  obtain ⟨one, two, three⟩ := record.2
  have get0 : readLE s.mem (entry + 64#64) 8 = wit :=
    (congrArg (readLE s.mem · 8) (BitVec.add_zero _)).symm.trans one
  have get1 : readLE s.mem (entry + 72#64) 8 = word count :=
    (congrArg (readLE s.mem · 8) (at_ 8)).symm.trans two
  have get2 : readLE s.mem (entry + 80#64) 8 = cap :=
    (congrArg (readLE s.mem · 8) (at_ 16)).symm.trans three
  refine from_pc run.pc ?_
  go_step text run [r0]
  rw [ite_eq_right (by decide)]
  go_step text run [F.engine h, field% e 24 8 (word v.size), field% e 72 8 (word v.input)]
  refine ⟨h.get user 256 8 F.top, e.get user 24 8 (by decide), e.get user 72 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    have := inside
    rw [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    simp only [word, BitVec.toNat_ofNat]
    refine ⟨by omega, fun eq => ?_⟩
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at this
    omega)]
  go_step text run [field% e 16 8 (v.inputs), scaled, slot.2, get0, get1, get2]
  exact ⟨e.get user 16 8 (by decide), user.read slot.1, part 0 (by decide), part 8 (by decide),
    part 16 (by decide), h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, get0, get1, get2⟩

/-- Step returns the error of a function that it called after the script. -/
theorem declines {o : Nat → Word}
    (h : Kept p H Loop.turnLayout sp g depth I start first (Loop.stepSaved vm back o) cost s.mem)
    (code : Linked p I start (step, btcdAMD64EngineStep)) (user : Canonical p)
    (canonical : back.toNat < 2 ^ 47) (place : off = 1095 ∨ off = 1157)
    (run : Runs (step + word off) sp g s) (bad : s.regs 0 ≠ 0) :
    CheckedArrives p s fun t => Runs back (sp + word 256) g t ∧ t.regs 3 = s.regs 0 ∧
      t.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 248#64) 8 = back := known% h 248 8 back
  rcases place with rfl | rfl
  · refine from_pc run.pc ?_
    go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run [ret]
    exact ⟨h.get user 240 8 (by decide), h.get user 248 8 (by decide), canonical, rfl, rfl,
      run.thread, run.low, run.high⟩
  · refine from_pc run.pc ?_
    go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run [ret]
    exact ⟨h.get user 240 8 (by decide), h.get user 248 8 (by decide), canonical, rfl, rfl,
      run.thread, run.low, run.high⟩

/-- If verifyWitnessProgram returned nil, Step goes on as after each script. -/
theorem passes (F : Held L vm l) (h : Kept p H L sp g depth I start first l cost s.mem)
    (code : Linked p I start (step, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (step + word 1157) sp g s) (r0 : s.regs 0 = 0) :
    CheckedArrives p s fun t => Runs (step + word 1220) sp g t ∧ t.regs 2 = vm ∧
      t.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1220 run [r0]
  rw [ite_eq_right (by decide)]
  go_step text 1220 run [F.engine h]
  exact ⟨h.get user 256 8 F.top, by dsimp only; decide, _, .refl,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.WitnessTurn
