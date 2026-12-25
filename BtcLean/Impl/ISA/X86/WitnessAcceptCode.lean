import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.WitnessStartCode

/-!
  # The choice of verifyWitnessProgram for a later version on x86-64

  A witness program with a version from 1 to 16 starts no script, except for Taproot.
  Then btcd's verifyWitnessProgram only looks at the main stack.

  Checked claims:
  * Without the flag for Taproot a program of version 1 with 32 bytes comes to the return
    of nil at once, if it is not inside P2SH.
  * Each other program of these versions comes to the test for a pay-to-anchor program.
  * This test compares a program of version 1 with two bytes, and only such a one.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine)

set_option maxRecDepth 32768

/-- The words of an engine with a program of `size` bytes at `data` and of the version `n`.
The main stack at `main` has one item. -/
abbrev laterFields (flags mark main data : Word) (size n : Nat) : Fields :=
  [(0, 4, flags), (82, 1, mark), (288, 8, main), (296, 8, word 1), (384, 8, word n),
    (392, 8, data), (400, 8, word size)]

variable {p : Permissions} {H : GoHeap} {sp g link vm main wit cap data flags mark : Word}
  {depth count cost size n : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {l : Fields}

/-- A later version leaves the case of version zero. -/
theorem leaves_zero (h : Kept p H layout sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main
      (laterFields flags mark main data size n))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (run : Runs (here + word 61) sp g s) (r0 : s.regs 0 = vm) (some' : data ≠ 0) (later : n ≠ 0)
    (small : n < 2 ^ 63) :
    CheckedArrives p s fun u => Runs (here + word 1382) sp g u ∧
      (u.regs 0 = vm ∧ u.regs 2 = data ∧ u.regs 6 = word size) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1382 run [r0, field% e 392 8 data, field% e 400 8 (word size)]
  refine ⟨e.get user 392 8 (by decide), e.get user 400 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some')]
  go_step text 1382 run [r0, field% e 384 8 (word n)]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [show (0 : Word) = word 0 from rfl, word_test small 0 (by decide)]
    simpa using later)]
  go_step text 1382 run []
  go_step text 1382 run []
  rw [ite_eq_right (by simpa using some')]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨r0, rfl, rfl⟩, rfl⟩

/-- Each program that starts no script, except for a version 1 program of 32 bytes, comes to
the test for a pay-to-anchor program. -/
theorem skips (h : Kept p H layout sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main
      (laterFields flags mark main data size n))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (run : Runs (here + word 1382) sp g s) (r0 : s.regs 0 = vm) (r2 : s.regs 2 = data)
    (r6 : s.regs 6 = word size) (small : n < 2 ^ 63 ∧ size < 2 ^ 63)
    (marked : mark = 0 ∨ mark = 1)
    (other : ¬(n = 1 ∧ size = 32 ∧ mark = 0)) :
    CheckedArrives p s fun u => Runs (here + word 1605) sp g u ∧
      (u.regs 0 = vm ∧ u.regs 2 = data ∧ u.regs 6 = word size) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1605 run [r0, field% e 384 8 (word n)]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  by_cases one : n = 1
  swap
  · rw [ite_eq_left (by
      rw [show (1 : Word) = word 1 from rfl, word_test small.1 1 (by decide)]
      simpa using one)]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
      ⟨r0, r2, r6⟩, rfl⟩
  subst one
  rw [ite_eq_right (by decide)]
  go_step text 1605 run [r6]
  by_cases two : size = 32
  swap
  · rw [ite_eq_left (by
      rw [show (32 : Word) = word 32 from rfl, word_test small.2 32 (by decide)]
      simpa using two)]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
      ⟨r0, r2, r6⟩, rfl⟩
  subst two
  rw [ite_eq_right (by decide)]
  go_step text 1605 run [r0, field% e 82 1 mark]
  refine ⟨e.get user 82 1 (by decide), ?_⟩
  obtain rfl : mark = 1 := marked.resolve_left fun zero => other ⟨rfl, rfl, zero⟩
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    ⟨r0, r2, r6⟩, rfl⟩

/-- The first word of the engine. -/
theorem first_flags {a : StackArea} {m : Memory} {E : Fields} (e : Engine p H a I m vm main E)
    (mem : (0, 4, flags) ∈ E) : readLE m vm 4 = flags :=
  (congrArg (readLE m · 4) (BitVec.add_zero vm).symm).trans (e.holds _ mem)

/-- Without the flag for Taproot a program of version one with 32 bytes comes to a return. -/
theorem unready (h : Kept p H layout sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main
      (laterFields flags 0 main data 32 1))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (run : Runs (here + word 1382) sp g s) (r0 : s.regs 0 = vm) (r6 : s.regs 6 = word 32)
    (off : flags &&& 65536 = 0) :
    CheckedArrives p s fun u => Runs (here + word 1592) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have zero := first_flags e (.head _)
  refine from_pc run.pc ?_
  go_step text 1592 run [r0, field% e 384 8 (word 1)]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text 1592 run [r6]
  rw [ite_eq_right (by decide)]
  go_step text 1592 run [r0, field% e 82 1 0]
  refine ⟨e.get user 82 1 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text 1592 run [r0, zero]
  refine ⟨by simpa using e.get user 0 4 (by decide), ?_⟩
  rw [ite_eq_left (by
    revert off
    generalize flags = x
    intro off
    simp only [BitVec.ofNat_eq_ofNat] at off ⊢
    bv_decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- A program that is no pay-to-anchor program by its version or its length comes to the
default case. -/
theorem plain (h : Kept p H layout sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main
      (laterFields flags mark main data size n))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (run : Runs (here + word 1605) sp g s) (r0 : s.regs 0 = vm) (r6 : s.regs 6 = word size)
    (small : n < 2 ^ 63 ∧ size < 2 ^ 63) (other : ¬(n = 1 ∧ size = 2)) :
    CheckedArrives p s fun u => Runs (here + word 1733) sp g u ∧ u.regs 0 = vm ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1733 run [r0, field% e 384 8 (word n)]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  by_cases one : n = 1
  swap
  · rw [ite_eq_left (by
      rw [show (1 : Word) = word 1 from rfl, word_test small.1 1 (by decide)]
      simpa using one)]
    go_step text 1733 run []
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
      r0, rfl⟩
  subst one
  rw [ite_eq_right (by decide)]
  go_step text 1733 run [r6]
  rw [ite_eq_right (by
    rw [show (2 : Word) = word 2 from rfl, word_test small.2 2 (by decide)]
    simpa using fun two : size = 2 => other ⟨rfl, two⟩)]
  go_step text 1733 run []
  go_step text 1733 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    r0, rfl⟩

/-- A stored pair of bytes reads back. -/
private theorem read_pair (a : Word) (q : Memory) :
    readLE (storeLE 2 q a (BitVec.zeroExtend 64 (29518 : BitVec 16))) a 2 = 29518 := by
  have off (i : Nat) (hi : i < 2) : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  simp only [readLE, storeLE, off 0 (by decide), off 1 (by decide), Nat.reduceLT, ↓reduceIte,
    Nat.reduceMul]
  decide

/-- The bytes of the pay-to-anchor program. -/
private theorem pair_stored {q : Memory} {a : Word} (held : readLE q a 2 = 29518) :
    Stored a [0x4e, 0x73] q := fun i lt => by
  have lt : i < 2 := lt
  rw [← readLE_byte q a (by decide) lt, held]
  interval_cases i <;> rfl

/-- For a program of version one with two bytes the function writes the bytes of the
pay-to-anchor program and compares them. -/
theorem anchors
    (h : Kept p H layout sp g depth I start first (spilled vm wit cap link count) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main
      (laterFields flags mark main data 2 1))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 1605) sp g s) (r0 : s.regs 0 = vm)
    (r2 : s.regs 2 = data) (r6 : s.regs 6 = word 2) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (spilled vm wit cap link count) cost m ∧
      Enters btcdAMD64MemEqualBase (here + word 1656) sp g m u ∧ u.regs 0 = data ∧
      u.regs 3 = sp + word 138 ∧ u.regs 1 = 2 ∧ Stored (sp + word 138) [0x4e, 0x73] m := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0, field% e 384 8 (word 1)]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [r6]
  rw [ite_eq_left (by decide)]
  go_step text run []
  refine Kept.put user h code 138 2 (x := 29518) (of_decide_eq_true rfl) (by decide)
    (fun q => read_pair _ q) fun q h text => ?_
  go_step text run [r2]
  have held : readLE q (sp + word 138) 2 = 29518 := h.holds (138, 2, 29518) (.head _)
  go_forget h (spilled vm wit cap link count)
  refine ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl,
    pair_stored held⟩

/-- The result of this comparison. -/
theorem anchored
    (h : Kept p H layout sp g depth I start first (spilled vm wit cap link count) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main
      (laterFields flags mark main data size n))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (run : Runs (here + word 1656) sp g s)
    (bit : (s.regs 0).truncate 8 = 0 ∨ (s.regs 0).truncate 8 = 1) :
    CheckedArrives p s fun u =>
      (Runs (here + word 1733) sp g u ∨ Runs (here + word 1680) sp g u) ∧ u.regs 0 = vm ∧
        u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1680 1733 run [known% h 392 8 vm]
  refine ⟨h.get user 392 8 (by decide), ?_⟩
  go_step text 1680 1733 run []
  rcases bit with bit | bit
  · rw [ite_eq_left (by
      revert bit
      generalize s.regs 0 = x
      intro bit
      simp only [BitVec.ofNat_eq_ofNat] at bit ⊢
      bv_decide)]
    exact ⟨by dsimp only; decide, _, .refl,
      .inl ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl⟩
  rw [ite_eq_right (by
    revert bit
    generalize s.regs 0 = x
    intro bit
    simp only [BitVec.ofNat_eq_ofNat] at bit ⊢
    bv_decide)]
  go_step text 1680 1733 run [field% e 82 1 mark]
  refine ⟨e.get user 82 1 (by decide), ?_⟩
  split
  · exact ⟨by dsimp only; decide, _, .refl,
      .inl ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl⟩
  · exact ⟨by dsimp only; decide, _, .refl,
      .inr ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.WitnessStart
