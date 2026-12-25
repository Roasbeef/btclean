import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.MultisigImages
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackImages

/-!
  # The code of btcd's OP_CHECKSIGVERIFY and OP_CHECKMULTISIGVERIFY on RV64

  Both functions have the same code. They call the check, return its error if
  it has one, and otherwise call abstractVerify with an error code of their own.
  They differ in the address of the check and in that code.

  Checked claims:
  * Each of the two functions has the four blocks that the shared proof needs.
-/

namespace BtcLean.Impl.ISA.RV64.CheckVerify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The function at `base` opens its frame, saves the opcode record and the
engine, and calls `inner` with its own arguments. -/
def Opens (base inner : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (sp : Word), Mapped base code m →
    TextAccess p base code.size → r 2 = sp + 48 → DataAccess p.readable (r 27 + 16) 8 →
    (readLE m (r 27 + 16) 8).toNat < (sp + 48).toNat → Span p.writable sp 96 →
    sp.toNat % 8 = 0 → CheckedArrives p ⟨base, r, m⟩ fun t =>
      t.pc = inner ∧ t.regs 1 = base + word 54 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
        t.regs 14 = r 14 ∧
        t.mem = puts m sp
          [(0, 8, r 1), (0, 8, r 1), (64, 8, r 11), (56, 8, r 10), (88, 8, r 14)]

/-- After the check, an error goes to the caller. -/
def Stops (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory), Mapped base code m →
    TextAccess p base code.size → DataAccess p.readable (r 2) 8 → r 10 ≠ 0 →
    CheckedArrives p ⟨base + word 54, r, m⟩ fun t =>
      t.pc = readLE m (r 2) 8 &&& ~~~1 ∧ t.regs 2 = r 2 + 48 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 10 ∧ t.mem = m

/-- After the check without an error, the function calls abstractVerify with
the saved record, the saved engine and the error code `no`. -/
def Asks (base : Word) (code : Array (BitVec 8)) (no : Word) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory), Mapped base code m →
    TextAccess p base code.size → r 10 = 0 → DataAccess p.readable (r 2 + 56) 8 →
    DataAccess p.readable (r 2 + 88) 8 →
    CheckedArrives p ⟨base + word 54, r, m⟩ fun t =>
      t.pc = btcdRV64AbstractVerifyBase ∧ t.regs 1 = base + word 68 ∧ t.regs 2 = r 2 ∧
        t.regs 27 = r 27 ∧ t.regs 10 = readLE m (r 2 + 56) 8 ∧
        t.regs 11 = readLE m (r 2 + 88) 8 ∧ t.regs 12 = no ∧ t.mem = m

/-- The function returns the result of abstractVerify. -/
def Closes (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory), Mapped base code m →
    TextAccess p base code.size → DataAccess p.readable (r 2) 8 →
    CheckedArrives p ⟨base + word 68, r, m⟩ fun t =>
      t.pc = readLE m (r 2) 8 &&& ~~~1 ∧ t.regs 2 = r 2 + 48 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 10 ∧ t.mem = m

/-- The whole function: a check at `inner` and abstractVerify with the error
code `no`. -/
def Wraps (base inner : Word) (code : Array (BitVec 8)) (no : Word) : Prop :=
  Opens base inner code ∧ Stops base code ∧ Asks base code no ∧ Closes base code ∧
    base + word 54 &&& ~~~1 = base + word 54 ∧ base + word 68 &&& ~~~1 = base + word 68

/-- Decode one of the two functions. -/
macro "rvWrapper" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro p r m sp image run stack guard room write align
    rv_block image
    refine ⟨guard, ?_⟩
    rw [stack, ite_eq_left (by exact decide_eq_true room)]
    rv_block image
    have mapped := image
    have ex := run
    frame_run mapped ex run write align [stack]
    exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro p r m image run read bad
    rv_block image
    rw [ite_eq_left (by simpa using bad)]
    rv_block image
    exact ⟨read, trivial⟩
  · intro p r m image run fine one two
    rv_block image
    rw [fine, ite_eq_right (by decide)]
    rv_block image
    exact ⟨one, two, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro p r m image run read
    rv_block image
    exact ⟨read, trivial⟩))

/-- OP_CHECKSIGVERIFY. -/
theorem checkSig_wraps : Wraps btcdRV64OpCheckSigVerifyBase btcdRV64OpcodeCheckSigBase
    btcdRV64OpCheckSigVerify 23 := by
  rvWrapper

/-- OP_CHECKMULTISIGVERIFY. -/
theorem checkMultiSig_wraps : Wraps btcdRV64OpCheckMultiSigVerifyBase
    btcdRV64OpCheckMultiSigBase btcdRV64OpCheckMultiSigVerify 24 := by
  rvWrapper

end BtcLean.Impl.ISA.RV64.CheckVerify
