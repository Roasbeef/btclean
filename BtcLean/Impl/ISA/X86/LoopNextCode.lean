import BtcLean.Impl.ISA.LoopList
import BtcLean.Impl.ISA.LoopScript
import BtcLean.Impl.ISA.StackWords
import BtcLean.Impl.ISA.X86.LoopBoard
import BtcLean.Impl.ISA.X86.LoopStepCode
import BtcLean.Impl.ISA.X86.PayToHashInstall

/-!
  # The code of Step between two scripts on x86-64

  At the end of a script Step first tests for an open conditional. Then it calls
  DropN to clear the altstack, and it clears two counters. In the default case
  it counts the script. It skips one empty script and loads the slice of the
  next one, if there is one.

  Checked claims:
  * Each block does what this module says, for every number of scripts.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop (ScriptAt Scripts nextIndex)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- The frame of Step with the words above it that belong to its callers. -/
abbrev turnLayout : Layout := ⟨248, 56⟩

/-- The words that Step keeps in its frame: the address of the tokenizer, the
return address and the engine. The words above them belong to the callers. -/
abbrev stepSaved (vm back : Word) (o : Nat → Word) : Fields :=
  [(232, 8, vm + 176), (248, 8, back), (256, 8, vm), (264, 8, o 0), (272, 8, o 1), (280, 8, o 2),
    (288, 8, o 3), (296, 8, o 4), (304, 8, o 5)]

/-- Step between two calls at the end of a script. -/
abbrev Turning (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (vm back : Word) (o : Nat → Word) (m : Memory) : Prop :=
  Stage p H turnLayout (switchWords vm) sp g depth I start first (stepSaved vm back o) 0 m

/-- The default case: the first script of a spend that is not P2SH, the second
script if there is no witness program either, the third one if there is nothing
to do after it, and all later ones. -/
def Default (index : Nat) (mark program : Word) : Prop :=
  (index = 0 ∧ mark = 0) ∨ (index = 1 ∧ mark = 0 ∧ program = 0) ∨
    (index = 2 ∧ (program = 0 ∨ mark = 0)) ∨ 3 ≤ index

namespace Stepping

variable {p : Permissions} {H : GoHeap} {sp g vm back table mark program data room x : Word}
  {depth n k len : Nat} {I : Word → Prop} {start first : Memory} {s : State} {S : Scripts}
  {o : Nat → Word}

/-- An index is not a small number. -/
theorem index_ne (small : n < 2 ^ 63) (i : Nat) (few : i < 2 ^ 63) :
    (word n == word i) = decide (n = i) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact StackWords.word_inj small few

/-- With an open conditional Step goes to the error. -/
theorem unclosed {cost : Nat}
    (b : Kept p H turnLayout sp g depth I start first (stepSaved vm back o) cost s.mem)
    (code : Linked p I start (btcdAMD64EngineStepBase, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (btcdAMD64EngineStepBase + word 412) sp g s) (self : s.regs 0 = vm)
    (read : Span p.readable vm 440) (some' : readLE s.mem (vm + 360) 8 ≠ 0) :
    CheckedArrives p s fun t => Runs (btcdAMD64EngineStepBase + word 1685) sp g t ∧
      t.mem = s.mem := by
  have ex := code.1
  have text := code.now b.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [self]
  refine ⟨user.read (read.field 360 8 (by decide)), ?_⟩
  rw [ite_eq_left (by simpa using some')]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- Without one it asks DropN to clear the altstack. -/
theorem closes {cost : Nat}
    (b : Kept p H turnLayout sp g depth I start first (stepSaved vm back o) cost s.mem)
    (code : Linked p I start (btcdAMD64EngineStepBase, btcdAMD64EngineStep)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (btcdAMD64EngineStepBase + word 412) sp g s)
    (self : s.regs 0 = vm) (read : Span p.readable vm 440)
    (none : readLE s.mem (vm + 360) 8 = 0) (depth_ : readLE s.mem (vm + 328) 8 = x) :
    CheckedArrives p s fun t =>
      Enters btcdAMD64DropNBase (btcdAMD64EngineStepBase + word 453) sp g s.mem t ∧
        t.regs 0 = vm + 320 ∧ t.regs 3 = x := by
  have ex := code.1
  have text := code.now b.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [self, none]
  refine ⟨user.read (read.field 360 8 (by decide)), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [self, depth_]
  exact ⟨user.read (read.field 328 8 (by decide)), b.below user deep, by dsimp only; decide,
    _, .refl, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- Step clears two counters. -/
theorem clears_counts (b : Turning p H sp g depth I start first vm back o s.mem)
    (e : Board p H ⟨sp, depth, turnLayout.top⟩ I s.mem vm
      [(152, 8, word n), (136, 8, word k), (128, 8, table), (82, 1, mark), (392, 8, program),
        (80, 2, 0), (328, 8, 0)])
    (code : Linked p I start (btcdAMD64EngineStepBase, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (btcdAMD64EngineStepBase + word 453) sp g s) :
    CheckedArrives p s fun t => Runs (btcdAMD64EngineStepBase + word 483) sp g t ∧
      t.regs 0 = vm ∧ Turning p H sp g depth I start first vm back o t.mem ∧
      Board p H ⟨sp, depth, turnLayout.top⟩ I t.mem vm
        [(160, 8, 0), (376, 8, 0), (152, 8, word n), (136, 8, word k), (128, 8, table),
          (82, 1, mark), (392, 8, program), (80, 2, 0), (328, 8, 0)] := by
  have ex := code.1
  have k0 := b.kept
  have text := code.now k0.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 483 run [known% k0 256 8 (vm)]
  refine ⟨k0.get user 256 8 (by decide), ?_⟩
  refine e.write user b code 376 8 (by simp) 376 8 (by decide) rfl (fun q => read_word _ _ q)
    fun m eq b e text => ?_
  simp +decide only [updated, List.filter] at e
  go_step text 483 run []
  refine e.write user b code 152 16 (by simp) 160 8 (by decide) rfl (fun q => read_word _ _ q)
    fun m eq b e text => ?_
  simp +decide only [updated, List.filter] at e
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl,
    b, e⟩

/-- Step goes on to count the script. This is the case of the first script of a
spend without the P2SH mark. -/
theorem chooses_first (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (run : Runs (btcdAMD64EngineStepBase + word 483) sp g s) (self : s.regs 0 = vm)
    (read : UserSpan p.readable vm 440) (at_ : readLE s.mem (vm + 152) 8 = word 0)
    (tag : readLE s.mem (vm + 82) 1 = 0) :
    CheckedArrives p s fun t => Runs (btcdAMD64EngineStepBase + word 1206) sp g t ∧
      t.regs 0 = vm ∧ t.regs 1 = word 0 ∧ t.mem = s.mem := by
  subst self
  have mark_ : UserSpan p.readable (s.regs 0 + 82) 1 := read.field 82 1 (by decide)
  have text := code
  refine from_pc run.pc ?_
  go_step text 1206 run [at_]
  refine ⟨read.field 152 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text 1206 run [tag]
  refine ⟨mark_, ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 1206 run []
  go_step text 1206 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread,
    run.low, run.high⟩, rfl, rfl, rfl⟩

/-- Step goes on to count the script. This is the case of the second script
without the P2SH mark and without a witness program. -/
theorem chooses_second (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (run : Runs (btcdAMD64EngineStepBase + word 483) sp g s) (self : s.regs 0 = vm)
    (read : UserSpan p.readable vm 440) (at_ : readLE s.mem (vm + 152) 8 = word 1)
    (tag : readLE s.mem (vm + 82) 1 = 0) (witness : readLE s.mem (vm + 392) 8 = 0) :
    CheckedArrives p s fun t => Runs (btcdAMD64EngineStepBase + word 1206) sp g t ∧
      t.regs 0 = vm ∧ t.regs 1 = word 1 ∧ t.mem = s.mem := by
  subst self
  have mark_ : UserSpan p.readable (s.regs 0 + 82) 1 := read.field 82 1 (by decide)
  have program_ : UserSpan p.readable (s.regs 0 + 392) 8 := read.field 392 8 (by decide)
  have text := code
  refine from_pc run.pc ?_
  go_step text 1206 run [at_]
  refine ⟨read.field 152 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 1206 run []
  go_step text 1206 run [tag]
  refine ⟨mark_, ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text 1206 run []
  go_step text 1206 run [witness]
  refine ⟨program_, ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text 1206 run []
  go_step text 1206 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread,
    run.low, run.high⟩, rfl, rfl, rfl⟩

/-- Step goes on to count the script. This is the case of the third script. -/
theorem chooses_third (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (run : Runs (btcdAMD64EngineStepBase + word 483) sp g s) (self : s.regs 0 = vm)
    (read : UserSpan p.readable vm 440) (at_ : readLE s.mem (vm + 152) 8 = word 2)
    (tag : readLE s.mem (vm + 82) 1 = mark)
    (witness : readLE s.mem (vm + 392) 8 = program) (which : program = 0 ∨ mark = 0) :
    CheckedArrives p s fun t => Runs (btcdAMD64EngineStepBase + word 1206) sp g t ∧
      t.regs 0 = vm ∧ t.regs 1 = word 2 ∧ t.mem = s.mem := by
  subst self
  have mark_ : UserSpan p.readable (s.regs 0 + 82) 1 := read.field 82 1 (by decide)
  have program_ : UserSpan p.readable (s.regs 0 + 392) 8 := read.field 392 8 (by decide)
  have text := code
  refine from_pc run.pc ?_
  go_step text 1206 run [at_]
  refine ⟨read.field 152 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 1206 run []
  go_step text 1206 run []
  go_step text 1206 run [witness]
  refine ⟨program_, ?_⟩
  by_cases plain : program = 0
  · rw [ite_eq_left (by simpa using plain)]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread,
    run.low, run.high⟩, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simpa using plain)]
  obtain rfl := which.resolve_left plain
  go_step text 1206 run [tag]
  refine ⟨mark_, ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread,
    run.low, run.high⟩, rfl, rfl, rfl⟩

/-- Step goes on to count the script. This is the case of all later scripts. -/
theorem chooses_later (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (run : Runs (btcdAMD64EngineStepBase + word 483) sp g s) (self : s.regs 0 = vm)
    (read : UserSpan p.readable vm 440) (at_ : readLE s.mem (vm + 152) 8 = word n)
    (big : 3 ≤ n) (small : n < 2 ^ 62) :
    CheckedArrives p s fun t => Runs (btcdAMD64EngineStepBase + word 1206) sp g t ∧
      t.regs 0 = vm ∧ t.regs 1 = word n ∧ t.mem = s.mem := by
  subst self
  have text := code
  refine from_pc run.pc ?_
  go_step text 1206 run [at_]
  refine ⟨read.field 152 8 (by decide), ?_⟩
  have ne (i : Nat) (few : i < 3) : ¬(word n == word i) = true := by
    rw [index_ne (by omega) i (by omega), decide_eq_true_eq]
    omega
  rw [ite_eq_left (by simpa using ne 0 (by decide))]
  go_step text 1206 run []
  rw [ite_eq_left (by simpa using ne 1 (by decide))]
  go_step text 1206 run []
  rw [ite_eq_left (by simpa using ne 2 (by decide))]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread,
    run.low, run.high⟩, rfl, rfl, rfl⟩

/-- In the default case Step goes on to count the script. -/
theorem chooses (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (run : Runs (btcdAMD64EngineStepBase + word 483) sp g s) (self : s.regs 0 = vm)
    (read : UserSpan p.readable vm 440) (at_ : readLE s.mem (vm + 152) 8 = word n)
    (tag : readLE s.mem (vm + 82) 1 = mark) (witness : readLE s.mem (vm + 392) 8 = program)
    (small : n < 2 ^ 62) (kind : Default n mark program) :
    CheckedArrives p s fun t => Runs (btcdAMD64EngineStepBase + word 1206) sp g t ∧
      t.regs 0 = vm ∧ t.regs 1 = word n ∧ t.mem = s.mem := by
  rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, which⟩ | big
  · exact chooses_first code ex run self read at_ tag
  · exact chooses_second code ex run self read at_ tag witness
  · exact chooses_third code ex run self read at_ tag witness which
  · exact chooses_later code ex run self read at_ big small

/-- Step counts the script. -/
theorem counts_script (b : Turning p H sp g depth I start first vm back o s.mem)
    (e : Board p H ⟨sp, depth, turnLayout.top⟩ I s.mem vm
      [(152, 8, word n), (136, 8, word k), (128, 8, table), (82, 1, mark), (392, 8, program),
        (80, 2, 0), (328, 8, 0)])
    (code : Linked p I start (btcdAMD64EngineStepBase, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (btcdAMD64EngineStepBase + word 453) sp g s) (small : n < 2 ^ 62)
    (read : Span p.readable vm 440) (kind : Default n mark program) :
    CheckedArrives p s fun t => Runs (btcdAMD64EngineStepBase + word 1220) sp g t ∧
      t.regs 2 = vm ∧ Turning p H sp g depth I start first vm back o t.mem ∧
      Board p H ⟨sp, depth, turnLayout.top⟩ I t.mem vm
        [(152, 8, word (n + 1)), (160, 8, 0), (376, 8, 0), (136, 8, word k), (128, 8, table),
          (82, 1, mark), (392, 8, program), (80, 2, 0), (328, 8, 0)] := by
  refine arrives_bind (clears_counts b e code user run) fun s1 ⟨run1, self1, b1, e1⟩ => ?_
  have ex := code.1
  dsimp only at ex
  refine arrives_bind (chooses (code.now b1.kept.frame) ex run1 self1 (user.read read)
    (board% e1 152 8 (word n)) (board% e1 82 1 mark) (board% e1 392 8 program) small kind)
    fun s2 ⟨run2, self2, last2, same2⟩ => ?_
  rw [← same2] at b1 e1
  have text := code.now b1.kept.frame
  dsimp only at text
  refine from_pc run2.pc ?_
  go_step text 1220 run2 [self2, last2]
  refine e1.write user b1 code 152 16 (by simp) 152 8 (by decide) rfl
    (fun q => (read_word _ _ q).trans (BitVec.ofNat_add n 1).symm) fun m eq b e text => ?_
  simp +decide only [updated, List.filter] at e
  go_step text 1220 run2 []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run2.stack, run2.thread, run2.low, run2.high⟩,
    self2, b, e⟩

/-- A script of the list is an input, so no step of the change moves it. -/
theorem entry_now {m : Memory} (b : Turning p H sp g depth I start first vm back o m) {i : Nat}
    {text : Word} {cap : Nat} {script : List UInt8}
    (entry : ScriptAt p I start table i text cap script) : ScriptAt p I m table i text cap script :=
  entry.kept fun x mem => ⟨mem, b.kept.frame.same x mem⟩

/-- The address of a field of the list. -/
theorem row_field (table : Word) (i : Nat) (c : Word) :
    table + ((word i + word i <<< 1) <<< 3 + c) = table + word (24 * i) + c := by
  rw [PayToHash.Set.slot_index, BitVec.add_assoc]

/-- Step skips the next script if it is empty. -/
theorem skips (b : Turning p H sp g depth I start first vm back o s.mem)
    (e : Board p H ⟨sp, depth, turnLayout.top⟩ I s.mem vm
      [(152, 8, word n), (160, 8, 0), (376, 8, 0), (136, 8, word k), (128, 8, table), (80, 2, 0),
        (328, 8, 0)])
    (code : Linked p I start (btcdAMD64EngineStepBase, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (btcdAMD64EngineStepBase + word 1220) sp g s) (self : s.regs 2 = vm)
    (small : k < 2 ^ 62 ∧ n < 2 ^ 62)
    (entry : ∀ i, n ≤ i → i < k → ScriptAt p I start table i (S i).2.1 (S i).2.2 (S i).1) :
    CheckedArrives p s fun t => Runs (btcdAMD64EngineStepBase + word 1276) sp g t ∧
      t.regs 2 = vm ∧ Turning p H sp g depth I start first vm back o t.mem ∧
      Board p H ⟨sp, depth, turnLayout.top⟩ I t.mem vm
        [(152, 8, word (nextIndex S n k)), (160, 8, 0), (376, 8, 0), (136, 8, word k),
          (128, 8, table), (80, 2, 0), (328, 8, 0)] := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1276 run [self, board% e 152 8 (word n), board% e 136 8 (word k)]
  refine ⟨e.get user 152 8 (by decide), e.get user 136 8 (by decide), ?_⟩
  rw [StackWords.word_int (by omega), StackWords.word_int (by omega)]
  by_cases more : n < k
  swap
  · rw [ite_eq_left (by simpa using more)]
    have eq : nextIndex S n k = n := ite_eq_right fun yes => more yes.1
    rw [eq]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, self,
      b, e⟩
  rw [ite_eq_right (by simpa using more)]
  have at_ := entry_now b (entry n le_rfl more)
  go_step text 1276 run [self]
  have ne : (word k == word n) = false := by
    rw [index_ne (by omega) n (by omega), decide_eq_false_iff_not]
    omega
  have valk : (word k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have valn : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [ne, valk, valn, ite_eq_right (by simp; omega)]
  go_step text 1276 run [self, board% e 128 8 table]
  rw [show table + ((word n + word n <<< 1) <<< 3 + 8) = table + word (24 * n) + 8 from
    row_field table n 8, at_.record.2.2.1]
  refine ⟨e.get user 128 8 (by decide),
    user.read ((at_.record.1.mono fun _ h => h.1).field 8 8 (by decide)), ?_⟩
  by_cases empty : (S n).1 = []
  · have eq : nextIndex S n k = n + 1 := ite_eq_left ⟨more, empty⟩
    rw [empty, ite_eq_right (by decide), eq]
    go_step text 1276 run [self]
    refine e.write user b code 152 16 (by simp) 152 8 (by decide) rfl
      (fun q => (read_word _ _ q).trans (BitVec.ofNat_add n 1).symm) fun m eq b e text => ?_
    simp +decide only [updated, List.filter] at e
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, self,
      b, e⟩
  have eq : nextIndex S n k = n := ite_eq_right fun yes => empty yes.2
  have some' : ¬(word (S n).1.length == word 0) = true := by
    have pos := List.length_pos_iff.mpr empty
    have size := at_.size.2.2
    rw [index_ne (by omega) 0 (by omega), decide_eq_true_eq]
    omega
  rw [ite_eq_left (by simpa using some'), eq]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, self,
    b, e⟩

/-- Step clears the position of the last OP_CODESEPARATOR. Then it loads the slice
of the script, or it goes to its end. -/
theorem picks {i cap : Nat} {text : Word} {script : List UInt8}
    (b : Turning p H sp g depth I start first vm back o s.mem)
    (e : Board p H ⟨sp, depth, turnLayout.top⟩ I s.mem vm
      [(152, 8, word i), (160, 8, 0), (376, 8, 0), (136, 8, word k), (128, 8, table), (80, 2, 0),
        (328, 8, 0)])
    (code : Linked p I start (btcdAMD64EngineStepBase, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (btcdAMD64EngineStepBase + word 1276) sp g s) (self : s.regs 2 = vm)
    (small : k < 2 ^ 62 ∧ i < 2 ^ 62)
    (entry : i < k → ScriptAt p I start table i text cap script) :
    CheckedArrives p s fun t => Turning p H sp g depth I start first vm back o t.mem ∧
      Board p H ⟨sp, depth, turnLayout.top⟩ I t.mem vm
        [(168, 8, 0), (152, 8, word i), (160, 8, 0), (376, 8, 0), (136, 8, word k),
          (128, 8, table), (80, 2, 0), (328, 8, 0)] ∧
      if i < k then Runs (btcdAMD64EngineStepBase + word 1478) sp g t ∧
        (t.regs 2 = 0 ∧ t.regs 0 = 0 ∧ t.regs 1 = 0) ∧
        t.regs 8 = text ∧ t.regs 9 = word script.length ∧ t.regs 6 = word cap
      else Runs (btcdAMD64EngineStepBase + word 1667) sp g t := by
  have ex := code.1
  have text' := code.now b.kept.frame
  dsimp only at text' ex
  refine from_pc run.pc ?_
  go_step text' 1478 1667 run [self]
  refine e.write user b code 168 8 (by simp) 168 8 (by decide) rfl (fun q => read_word _ _ q)
    fun m eq b e text' => ?_
  simp +decide only [updated, List.filter] at e
  go_step text' 1478 1667 run [self, board% e 152 8 (word i), board% e 136 8 (word k)]
  refine ⟨e.get user 152 8 (by decide), e.get user 136 8 (by decide), ?_⟩
  rw [StackWords.word_int (by omega), StackWords.word_int (by omega)]
  by_cases more : i < k
  swap
  · rw [ite_eq_left (by simpa using more)]
    refine ⟨by dsimp only; decide, _, .refl, b, e, ?_⟩
    rw [ite_eq_right more]
    exact ⟨rfl, run.stack, run.thread, run.low, run.high⟩
  rw [ite_eq_right (by simpa using more)]
  have at_ := entry_now b (entry more)
  go_step text' 1478 1667 run [self]
  have valk : (word k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have vali : (word i).toNat = i := Nat.mod_eq_of_lt (by omega)
  rw [valk, vali, ite_eq_right (by simpa using more)]
  go_step text' 1478 1667 run [self, board% e 128 8 table, board% e 80 2 0]
  have row (off : Nat) (fits : off + 8 ≤ 24) :=
    user.read ((at_.record.1.mono fun _ h => h.1).field off 8 fits)
  have zero : table + (word i + word i <<< 1) <<< 3 = table + word (24 * i) := by
    rw [PayToHash.Set.slot_index]
  have first : readLE m (table + word (24 * i)) 8 = text := by
    simpa using at_.record.2.1
  rw [zero, show table + ((word i + word i <<< 1) <<< 3 + 8) = table + word (24 * i) + 8 from
    row_field table i 8, show table + ((word i + word i <<< 1) <<< 3 + 16) =
    table + word (24 * i) + 16 from row_field table i 16, first, at_.record.2.2.1,
    at_.record.2.2.2, ite_eq_right (by decide)]
  refine ⟨e.get user 128 8 (by decide), e.get user 80 2 (by decide),
    by simpa using row 0 (by decide), row 8 (by decide), row 16 (by decide), ?_⟩
  go_step text' 1478 1667 run [self]
  refine ⟨by dsimp only; decide, _, .refl, b, e, ?_⟩
  rw [ite_eq_left more]
  exact ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl⟩, rfl,
    rfl, rfl⟩

/-- After the last script Step says that the engine is done. -/
theorem finishes {cost : Nat}
    (b : Kept p H turnLayout sp g depth I start first (stepSaved vm back o) cost s.mem)
    (code : Linked p I start (btcdAMD64EngineStepBase, btcdAMD64EngineStep)) (user : Canonical p)
    (canonical : back.toNat < 2 ^ 47) (run : Runs (btcdAMD64EngineStepBase + word 1667) sp g s) :
    CheckedArrives p s fun t => Runs back (sp + word 256) g t ∧ t.regs 0 = 1 ∧ t.regs 3 = 0 ∧
      t.mem = s.mem := by
  have ex := code.1
  have text := code.now b.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 248#64) 8 = back := known% b 248 8 back
  refine from_pc run.pc ?_
  go_step text run [ret]
  exact ⟨b.get user 240 8 (by decide), b.get user 248 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩

end Stepping

end BtcLean.Impl.ISA.X86.Loop
