import BtcLean.Impl.ISA.X86.PayToHashEngine
import BtcLean.Impl.ISA.X86.PayToHashView
import BtcLean.Impl.ISA.X86.WitnessStartErrors
import BtcLean.Impl.ISA.X86.WitnessStartSetup

/-!
  # The entry of verifyWitnessProgram on x86-64

  The function gets the engine and the witness of the input. The engine holds
  the version and the bytes of the program.

  Checked claims:
  * For version zero the function first tests the size of the program and the
    number of items of the witness.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine)

set_option maxRecDepth 32768

/-- The arguments of the function in its argument slots, and the return address. -/
abbrev spilled (vm wit cap link : Word) (count : Nat) : Fields :=
  [(400, 8, wit), (408, 8, word count), (416, 8, cap), (392, 8, vm), (384, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link vm main wit cap : Word} {depth count : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {v : Setup} {l : Fields}

/-- The function opens its frame and saves its arguments. -/
theorem saves (h : Kept p H layout sp g depth I start s.mem [(384, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (run : Runs here (sp + word 384) g s) (r0 : s.regs 0 = vm) (r3 : s.regs 3 = wit)
    (r1 : s.regs 1 = word count) (r7 : s.regs 7 = cap) :
    CheckedArrives p s fun u => Runs (here + word 61) sp g u ∧
      Kept p H layout sp g depth I start s.mem (spilled vm wit cap link count) 0 u.mem ∧
      (u.regs 0 = vm ∧ u.regs 3 = wit ∧ u.regs 1 = word count) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code h text run 384 376 256 [(384, 8, link)]
  simp only [r0]
  go_put user code h text 392 8 vm rfl
  go_step text 61 run [r7]
  go_put user code h text 416 8 cap rfl
  go_step text 61 run [r1]
  go_put user code h text 408 8 (word count) rfl
  go_step text 61 run [r3]
  go_put user code h text 400 8 wit rfl
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩, h,
    r0, r3, r1⟩

/-- The function opens its frame and loads the program. -/
theorem opens (h : Kept p H layout sp g depth I start s.mem [(384, 8, link)] 0 s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (run : Runs here (sp + word 384) g s) (r0 : s.regs 0 = vm) (r3 : s.regs 3 = wit)
    (r1 : s.regs 1 = word count) (r7 : s.regs 7 = cap) (some' : v.data ≠ 0) :
    CheckedArrives p s fun u => Runs (here + word 102) sp g u ∧
      Kept p H layout sp g depth I start s.mem (spilled vm wit cap link count) 0 u.mem ∧
      (u.regs 0 = vm ∧ u.regs 2 = v.data ∧ u.regs 6 = word v.size ∧ u.regs 3 = wit ∧
        u.regs 1 = word count) := by
  refine arrives_bind (saves h code user run r0 r3 r1 r7) fun u ⟨run, k, r0, r3, r1⟩ => ?_
  have e := e.kept k
  have ex := code.1
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 102 run [r0, field% e 392 8 (v.data), field% e 400 8 (word v.size),
    field% e 384 8 0]
  refine ⟨e.get user 392 8 (by decide), e.get user 400 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some')]
  go_step text 102 run [r0, field% e 384 8 0]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, k,
    r0, rfl, rfl, r3, r1⟩

/-- The registers and the frame after the entry of the function. -/
structure Opened (p : Permissions) (H : GoHeap) (sp g vm wit cap link : Word) (depth count : Nat)
    (I : Word → Prop) (start first : Memory) (v : Setup) (s : State) : Prop where
  /-- The function is before its test of the size. -/
  run : Runs (here + word 102) sp g s
  /-- The frame. -/
  kept : Kept p H layout sp g depth I start first (spilled vm wit cap link count) 0 s.mem
  /-- The engine, the program and the witness. -/
  regs : s.regs 0 = vm ∧ s.regs 2 = v.data ∧ s.regs 6 = word v.size ∧ s.regs 3 = wit ∧
    s.regs 1 = word count

/-- A test of a word against a small number. -/
theorem word_test {n : Nat} (small : n < 2 ^ 63) (i : Nat) (few : i < 2 ^ 63) :
    (word n == word i) = decide (n = i) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact word_eq_iff small few

/-- For a key hash program the witness must have two items. -/
theorem miscounts {first : Memory}
    (o : Opened p H sp g vm wit cap link depth count I start first v s)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (size : v.size = 20)
    (bad : count ≠ 2) (few : count < 2 ^ 63) :
    CheckedArrives p s fun u => Runs (here + word 482) sp g u ∧ u.mem = s.mem := by
  obtain ⟨run, h, r0, r2, r6, r3, r1⟩ := o
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 482 run [r6, size]
  rw [ite_eq_right (by decide)]
  go_step text 482 run [r1]
  rw [ite_eq_left (by
    rw [show (2 : Word) = word 2 from rfl, word_test few 2 (by decide)]
    simpa using bad)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- Then the function asks for the script of the key hash. -/
theorem asks_script {first : Memory}
    (o : Opened p H sp g vm wit cap link depth count I start first v s)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (deep : 8 ≤ depth) (size : v.size = 20) (two : count = 2) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64PayToPubKeyHashScriptBase (here + word 140) sp g s.mem u ∧
      u.regs 0 = v.data ∧ u.regs 3 = 20 ∧ u.regs 1 = v.room := by
  obtain ⟨run, h, r0, r2, r6, r3, r1⟩ := o
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r6, size]
  rw [ite_eq_right (by decide)]
  go_step text run [r1, two]
  rw [ite_eq_right (by decide)]
  go_step text run [r0, r2, r6, size, field% e 408 8 (v.room)]
  exact ⟨e.get user 408 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- A program of another size is an error. -/
theorem missizes {first : Memory}
    (o : Opened p H sp g vm wit cap link depth count I start first v s)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (short : v.size ≠ 20)
    (long : v.size ≠ 32) (few : v.size < 2 ^ 63) :
    CheckedArrives p s fun u => Runs (here + word 1295) sp g u ∧ u.mem = s.mem := by
  obtain ⟨run, h, r0, r2, r6, r3, r1⟩ := o
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1295 run [r6]
  rw [ite_eq_left (by
    rw [show (20 : Word) = word 20 from rfl, word_test few 20 (by decide)]
    simpa using short)]
  go_step text 1295 run [r6]
  rw [ite_eq_left (by
    rw [show (32 : Word) = word 32 from rfl, word_test few 32 (by decide)]
    simpa using long)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- A script hash program needs a witness with an item. -/
theorem misses {first : Memory}
    (o : Opened p H sp g vm wit cap link depth count I start first v s)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (size : v.size = 32)
    (none : count = 0) :
    CheckedArrives p s fun u => Runs (here + word 1217) sp g u ∧ u.mem = s.mem := by
  obtain ⟨run, h, r0, r2, r6, r3, r1⟩ := o
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1217 run [r6, size]
  rw [ite_eq_left (by decide)]
  go_step text 1217 run [r6, size]
  rw [ite_eq_right (by decide)]
  go_step text 1217 run [r1, none]
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

end BtcLean.Impl.ISA.X86.WitnessStart
