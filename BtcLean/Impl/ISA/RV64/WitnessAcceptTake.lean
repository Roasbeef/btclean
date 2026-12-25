import BtcLean.Impl.ISA.RV64.WitnessAcceptCode
import BtcLean.Impl.ISA.SameStore

/-!
  # verifyWitnessProgram accepts the main stack on RV64

  For a later version btcd calls witnessProgramAcceptStack. The compiler puts two copies of
  this function in verifyWitnessProgram. The script that leaves the program puts only its
  version below the program, so there is one item of one byte here.

  Checked claims:
  * If this byte is a true item, both copies keep this one item on the stack and go on. The
    memory does not change.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {r : Nat → Word} {m : Memory} {vm main ptr : Word}

/-- The main stack at `main` has one item of one byte at `ptr`. This byte is neither zero
nor the negative zero. -/
structure Single (p : Permissions) (m : Memory) (vm main ptr : Word) : Prop where
  /-- The engine. -/
  read : Span p.readable vm 440
  /-- The function may change the length of the stack. -/
  write : DataAccess p.writable (vm + 296) 8
  /-- It is aligned. -/
  lined : vm.toNat % 8 = 0
  /-- The header of the stack. -/
  header : readLE m (vm + 288) 8 = main ∧ readLE m (vm + 296) 8 = 1
  /-- Its row. -/
  row : Span p.readable main 24 ∧ main.toNat % 8 = 0
  /-- The item. -/
  item : readLE m main 8 = ptr ∧ readLE m (main + 8) 8 = 1
  /-- The byte. -/
  byte : DataAccess p.readable ptr 1 ∧ readLE m ptr 1 ≠ 0 ∧ readLE m ptr 1 ≠ 128

set_option hygiene false in
/-- The test of the byte, at the given offset. -/
macro "take_piece " off:num : tactic => `(tactic| (
  obtain ⟨five, six, seven⟩ := regs
  obtain ⟨access, some_, positive⟩ := S.byte
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase $off 46
  rw [six, seven, ite_eq_right (by decide)]
  rv_block mapped
  rw [five, seven, show 0 + ptr = ptr from BitVec.zero_add _]
  refine ⟨access, ?_⟩
  rw [ite_eq_right (by simpa using some_)]
  rv_block mapped
  rw [six, seven, ite_eq_right (by decide)]
  rv_block mapped
  rw [ite_eq_right (by simpa using Ne.symm positive)]
  rv_block mapped
  rw [self]
  refine putCode mapped ex S.write fun mapped => ?_
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩))

/-- From the test of the byte in the default case. -/
private theorem takes (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (S : Single p m vm main ptr) (regs : r 5 = ptr ∧ r 6 = 1 ∧ r 7 = 0) :
    CheckedArrives p ⟨verify + word 1688, r, m⟩ fun t =>
      t.pc = verify + word 1458 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = 0 ∧
        t.mem = m := by
  refine CheckedArrives.next (post := fun t => t.pc = verify + word 1458 ∧ t.regs 2 = r 2 ∧
    t.regs 27 = r 27 ∧ t.regs 5 = 0 ∧ t.mem = storeLE 8 m (vm + 296) 1) ?_
    fun t ⟨pc, sp, g, x, mem⟩ => ⟨t, .refl, pc, sp, g, x, mem.trans (store_same S.header.2)⟩
  take_piece 1688

/-- From the test of the byte in the case of a pay-to-anchor program. -/
private theorem takes_anchor (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (S : Single p m vm main ptr) (regs : r 5 = ptr ∧ r 6 = 1 ∧ r 7 = 0) :
    CheckedArrives p ⟨verify + word 1794, r, m⟩ fun t =>
      t.pc = verify + word 1776 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = 0 ∧
        t.mem = m := by
  refine CheckedArrives.next (post := fun t => t.pc = verify + word 1776 ∧ t.regs 2 = r 2 ∧
    t.regs 27 = r 27 ∧ t.regs 5 = 0 ∧ t.mem = storeLE 8 m (vm + 296) 1) ?_
    fun t ⟨pc, sp, g, x, mem⟩ => ⟨t, .refl, pc, sp, g, x, mem.trans (store_same S.header.2)⟩
  take_piece 1794

/-- The address of the top row of a stack with one item. -/
theorem one_row (main x : Word) : 24 * (1 : Word) + (-24 + (main + x)) = main + x := by
  bv_omega

/-- The header of the top item. -/
theorem Single.top (S : Single p m vm main ptr) :
    DataAccess p.readable (24 * (1 : Word) + (-24 + (main + 8))) 8 ∧
      DataAccess p.readable (24 * (1 : Word) + (-24 + main)) 8 ∧
      readLE m (24 * (1 : Word) + (-24 + (main + 8))) 8 = 1 ∧
      readLE m (24 * (1 : Word) + (-24 + main)) 8 = ptr := by
  have zero : 24 * (1 : Word) + (-24 + main) = main := by
    have := one_row main 0
    rwa [show main + 0 = main from BitVec.add_zero _] at this
  rw [one_row, zero]
  exact ⟨Spend.rvSlot S.row.1 S.row.2 (by decide) (by decide) (by decide),
    slot_first 8 S.row.1 S.row.2 (by decide) (by decide), S.item.2, S.item.1⟩

set_option hygiene false in
/-- The search for the top item, then the test of its byte, and then the way to the end of
the choice. The arguments are the first theorem for the test and the offset of the last
branch. -/
macro "accept_piece " test:ident last:num : tactic => `(tactic| (
  rintro ⟨_, r1, m1⟩ ⟨pc, sp, g, self1, regs, mem⟩
  dsimp only at pc sp g self1 regs mem
  subst pc m1
  refine ($test run image self1 S regs).next ?_
  rintro ⟨_, r2, m2⟩ ⟨pc, sp2, g2, five, mem⟩
  dsimp only at pc sp2 g2 five mem
  subst pc m2
  rw [← sp, ← g, ← sp2, ← g2]
  clear sp g sp2 g2
  generalize r2 = r at five ⊢
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase $last 4
  rw [five, ite_eq_left (by decide)]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩))

/-- The default case. -/
theorem accepts (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (S : Single p m vm main ptr) (flags : readLE m vm 4 &&& 8192 = 0) :
    CheckedArrives p ⟨verify + word 1308, r, m⟩ fun t =>
      t.pc = verify + word 1474 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.mem = m := by
  obtain ⟨one, two, three, four⟩ := S.top
  refine CheckedArrives.next (post := fun t => t.pc = verify + word 1688 ∧ t.regs 2 = r 2 ∧
    t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ (t.regs 5 = ptr ∧ t.regs 6 = 1 ∧ t.regs 7 = 0) ∧
      t.mem = m) ?_ ?_
  · numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1308 54
    rw [self]
    refine ⟨slot_first 4 S.read S.lined (by decide) (by decide), ?_⟩
    rw [ite_eq_right (by simpa using flags)]
    rv_block mapped
    simp only [self, S.header.2]
    refine ⟨Spend.rvSlot S.read S.lined (by decide) (by decide) (by decide), ?_⟩
    rw [ite_eq_right (by decide)]
    rv_block mapped
    simp only [self, S.header.1]
    refine ⟨Spend.rvSlot S.read S.lined (by decide) (by decide) (by decide), one, two, ?_⟩
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, self, ⟨four, three, rfl⟩, rfl⟩
  accept_piece takes 1458

/-- The case of a pay-to-anchor program. -/
theorem accepts_anchor (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (self : r 10 = vm)
    (S : Single p m vm main ptr) :
    CheckedArrives p ⟨verify + word 1268, r, m⟩ fun t =>
      t.pc = verify + word 1474 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.mem = m := by
  obtain ⟨one, two, three, four⟩ := S.top
  refine CheckedArrives.next (post := fun t => t.pc = verify + word 1794 ∧ t.regs 2 = r 2 ∧
    t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ (t.regs 5 = ptr ∧ t.regs 6 = 1 ∧ t.regs 7 = 0) ∧
      t.mem = m) ?_ ?_
  · numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1268 40
    simp only [self, S.header.2]
    refine ⟨Spend.rvSlot S.read S.lined (by decide) (by decide) (by decide), ?_⟩
    rw [ite_eq_right (by decide)]
    rv_block mapped
    simp only [self, S.header.1]
    refine ⟨Spend.rvSlot S.read S.lined (by decide) (by decide) (by decide), one, two, ?_⟩
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, self, ⟨four, three, rfl⟩, rfl⟩
  accept_piece takes_anchor 1776

end BtcLean.Impl.ISA.RV64.WitnessStart
