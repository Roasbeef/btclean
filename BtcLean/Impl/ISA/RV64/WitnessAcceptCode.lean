import BtcLean.Impl.ISA.RV64.WitnessStartCode

/-!
  # The choice of verifyWitnessProgram for a later version on RV64

  A witness program with a version from 1 to 16 starts no script, except for Taproot.
  Then btcd's verifyWitnessProgram only looks at the main stack.

  Checked claims:
  * Without the flag for Taproot a program of version 1 with 32 bytes returns nil at once,
    if it is not inside P2SH.
  * Each other program of these versions comes to the test for a pay-to-anchor program.
  * This test compares a program of version 1 with two bytes, and only such a one.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f vm prog : Word} {size n : Nat}

/-- The engine holds a program of `size` bytes at `prog` with the version `n`. -/
def Stored (p : Permissions) (m : Memory) (vm prog : Word) (size n : Nat) : Prop :=
  Span p.readable vm 440 ∧ vm.toNat % 8 = 0 ∧ readLE m (vm + 392) 8 = prog ∧ prog ≠ 0 ∧
    readLE m (vm + 400) 8 = word size ∧ readLE m (vm + 384) 8 = word n

/-- A small number and a constant. -/
theorem word_minus {n c : Nat} (small : n < 2 ^ 63) (low : c < 2 ^ 63) (other : n ≠ c) :
    word n + -word c ≠ 0 := by
  intro eq
  have := congrArg BitVec.toNat (show word n = word c by bv_decide)
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

/-- A later version leaves the case of version zero. -/
theorem leaves (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (stored : Stored p m vm prog size n) (some_ : n ≠ 0) (small : n < 2 ^ 63) :
    CheckedArrives p ⟨verify + word 52, r, m⟩ fun t =>
      t.pc = verify + word 1022 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧
        t.regs 5 = word size ∧ t.regs 6 = prog ∧ t.mem = m := by
  obtain ⟨read, lined, first, there, long, version⟩ := stored
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 52 20
  simp only [self, first, long]
  refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using there)]
  rv_block mapped
  simp only [self, version]
  have other := word_minus small (c := 0) (by decide) some_
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by
    rw [bne_iff_ne]
    generalize word n = x at other
    intro eq
    exact other (by bv_decide))]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, self, rfl, rfl, rfl⟩

/-- Without the flag for Taproot a program of version one with 32 bytes returns nil at
once. -/
theorem unready (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (stored : Stored p m vm prog 32 1) (here : r 5 = word 32 ∧ r 6 = prog)
    (mark : readLE m (vm + 82) 1 = 0) (flags : readLE m vm 4 &&& 65536 = 0) :
    CheckedArrives p ⟨verify + word 1022, r, m⟩ fun t =>
      t.pc = verify + word 1180 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m := by
  obtain ⟨read, lined, first, there, long, version⟩ := stored
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1022 44
  rw [here.2, ite_eq_right (by simpa using there)]
  rv_block mapped
  simp only [self, version]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [here.1, ite_eq_right (by decide)]
  rv_block mapped
  simp only [self, mark]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  simp only [self]
  refine ⟨slot_first 4 read lined (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by
    rw [beq_iff_eq]
    exact flags)]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- Each other program comes to the test for a pay-to-anchor program. -/
theorem later (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (stored : Stored p m vm prog size n) (small : n < 2 ^ 63 ∧ size < 2 ^ 63)
    (here : r 5 = word size ∧ r 6 = prog)
    (other : ¬(n = 1 ∧ size = 32 ∧ readLE m (vm + 82) 1 = 0)) :
    CheckedArrives p ⟨verify + word 1022, r, m⟩ fun t =>
      t.pc = verify + word 1192 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧
        t.regs 5 = word size ∧ t.regs 6 = prog ∧ t.mem = m := by
  obtain ⟨read, lined, first, there, long, version⟩ := stored
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1022 30
  rw [here.2, ite_eq_right (by simpa using there)]
  rv_block mapped
  simp only [self, version]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  by_cases one : n = 1
  swap
  · have away := word_minus small.1 (c := 1) (by decide) one
    rw [ite_eq_left (by rw [bne_iff_ne]; exact away)]
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, self, here.1, here.2, rfl⟩
  subst one
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [here.1]
  by_cases two : size = 32
  swap
  · have away := word_minus small.2 (c := 32) (by decide) two
    rw [ite_eq_left (by rw [bne_iff_ne]; exact away)]
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, self, here.1, here.2, rfl⟩
  subst two
  rw [ite_eq_right (by decide)]
  rv_block mapped
  simp only [self]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by rw [bne_iff_ne]; exact fun zero => other ⟨rfl, rfl, zero⟩)]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, self, here.1, here.2, rfl⟩

/-- A program that is no pay-to-anchor program by its version or its length comes to the
default case. -/
theorem plain (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (stored : Stored p m vm prog size n) (small : n < 2 ^ 63 ∧ size < 2 ^ 63)
    (here : r 5 = word size) (other : ¬(n = 1 ∧ size = 2)) :
    CheckedArrives p ⟨verify + word 1192, r, m⟩ fun t =>
      t.pc = verify + word 1308 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧
        t.mem = m := by
  obtain ⟨read, lined, first, there, long, version⟩ := stored
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1192 68
  simp only [self, version]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  by_cases one : n = 1
  swap
  · have away := word_minus small.1 (c := 1) (by decide) one
    rw [ite_eq_left (by rw [bne_iff_ne]; exact away)]
    rv_block mapped
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, self, rfl⟩
  subst one
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [here]
  have two : size ≠ 2 := fun two => other ⟨rfl, two⟩
  have away := word_minus small.2 (c := 2) (by decide) two
  rw [ite_eq_right (by rw [beq_iff_eq]; exact away)]
  rv_block mapped
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, self, rfl⟩

/-- For a program of version one with two bytes the function writes the bytes of the
pay-to-anchor program and compares them. -/
theorem anchors (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (stored : Stored p m vm prog 2 1) (here : r 5 = 2 ∧ r 6 = prog)
    (stack : r 2 = f) (write : Span p.writable f 432) (align : f.toNat % 8 = 0) :
    CheckedArrives p ⟨verify + word 1192, r, m⟩ fun t =>
      t.pc = btcdRV64MemEqualTrampolineBase ∧ t.regs 1 = verify + word 1242 ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = prog ∧ t.regs 11 = f + 146 ∧ t.regs 12 = 2 ∧
        t.mem = storeLE 1 (storeLE 1 m (f + 146) 78) (f + 147) 115 := by
  obtain ⟨read, lined, first, there, long, version⟩ := stored
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1192 50
  simp only [self, version]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [here.1, ite_eq_left (by decide)]
  rv_block mapped
  frame_run mapped ex image write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, here.2, rfl, rfl, rfl⟩

/-- The result of this comparison. -/
theorem anchored (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stored : Stored p m vm prog 2 1)
    (stack : r 2 = f) (write : Span p.readable f 432) (align : f.toNat % 8 = 0)
    (saved : readLE m (f + 392) 8 = vm) (bit : r 10 = 0 ∨ r 10 = 1) :
    CheckedArrives p ⟨verify + word 1242, r, m⟩ fun t =>
      (t.pc = verify + word 1308 ∨ t.pc = verify + word 1268) ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.mem = m := by
  obtain ⟨read, lined, first, there, long, version⟩ := stored
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1242 26
  rw [stack, saved]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rcases bit with bit | bit
  · rw [bit, ite_eq_left (by decide)]
    subst eq
    exact ⟨_, .refl, .inl rfl, stack, rfl, rfl, rfl⟩
  rw [bit, ite_eq_right (by decide)]
  rv_block mapped
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  split
  · subst eq
    exact ⟨_, .refl, .inl rfl, stack, rfl, rfl, rfl⟩
  · subst eq
    exact ⟨_, .refl, .inr rfl, stack, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
