import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.Access

/-!
  # Instructions that only the whole interpreter reaches on x86-64

  The key-hash and key spends run a few of the opcode handlers. The other
  handlers, the witness program check and their helpers use further
  instruction forms.

  Checked claims:
  * Each linked site decodes to the listed operation.
  * Nearby encodings of other registers, widths and selectors are rejected.
  * A doubleword fill writes exactly its span, and a widened carry is zero
    or all ones in the low half.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

/-- Element counts, flag bits and stack indexes use 32-bit registers. -/
theorem interpreterWords_decode :
    decodeAt coreAMD64EvalScript 3546 =
      some (.imulImm false 2 (.reg 2) 0xffffffffaaaaaaab, 6) ∧
    decodeAt coreAMD64EvalScript 15969 =
      some (.imulImm false 0 (.reg 0) 0xffffffffaaaaaaab, 6) ∧
    decodeAt coreAMD64EvalScript 15906 = some (.shr32 0 31, 3) ∧
    decodeAt coreAMD64EvalScript 16348 = some (.shr32 3 14, 3) ∧
    decodeAt coreAMD64EvalScript 3314 = some (.not32 6, 2) ∧
    decodeAt coreAMD64EvalScript 3192 = some (.cmov32 13 3 0, 3) ∧
    decodeAt coreAMD64EvalScript 7189 = some (.cmov32 5 0 3, 3) ∧
    decodeAt coreAMD64ScriptNum 481 = some (.shl32 3 7, 3) ∧
    decodeAt coreAMD64ScriptNum 245 = some (.cmov 3 2 (.reg 0), 4) ∧
    decodeAt coreAMD64StackCopy 668 =
      some (.imulImm true 6 (.mem false (some 4) none 0 16) 24, 6) := by
  decide +kernel

/-- The number opcodes compare signed quadwords. -/
theorem interpreterOrder_decode :
    decodeAt coreAMD64EvalScript 12484 = some (.setcc 12 (.reg 13), 4) ∧
    decodeAt coreAMD64EvalScript 12402 = some (.setcc 13 (.reg 13), 4) ∧
    decodeAt coreAMD64EvalScript 12432 = some (.setcc 14 (.reg 13), 4) ∧
    decodeAt coreAMD64EvalScript 12458 = some (.setcc 15 (.reg 13), 4) := by
  decide +kernel

/-- The timelock checks are later entries of the checker's table. -/
theorem interpreterCalls_decode :
    decodeAt coreAMD64EvalScript 6401 = some (.callSlot 16, 3) ∧
    decodeAt coreAMD64EvalScript 6592 = some (.callSlot 24, 3) ∧
    decodeAt coreAMD64EvalScript 20533 = some (.pushImm 3, 2) ∧
    decodeAt coreAMD64VerifyScript 1990 = some (.pushImm 0, 2) := by
  decide +kernel

/-- The opcodes that swap two pairs move their headers through XMM registers. -/
theorem interpreterVectors_decode :
    decodeAt coreAMD64EvalScript 7487 = some (.movdqaReg 1 2, 4) ∧
    decodeAt coreAMD64EvalScript 7491 = some (.shufpdOne 1 6, 5) ∧
    decodeAt coreAMD64EvalScript 17617 =
      some (.movqStore (.mem false (some 0) none 0 0) 0, 4) ∧
    decodeAt coreAMD64EvalScript 17621 =
      some (.movhps (.mem false (some 0) none 0 8) 0, 4) := by
  decide +kernel

/-- The witness script comparison reads one byte of the pushed script. The
witness program check fills a table of doublewords, loads aligned locals and
widens a carry. -/
theorem interpreterWitness_decode :
    decodeAt coreAMD64VerifyScript 3308 =
      some (.cmpRegByte 8 (.mem false (some 6) (some 2) 0 (-1)), 5) ∧
    decodeExact [0xf3, 0xab] = some .repStosd ∧
    decodeExact [0x66, 0x0f, 0x6f, 0x8d, 0xc0, 0xfd, 0xff, 0xff] =
      some (.movdqaFrame 1 (-576)) ∧
    decodeExact [0x19, 0xc0] = some (.sbb32 0 0) ∧
    decodeExact [0x48, 0x33, 0x42, 0x08] =
      some (.xor true (.reg 0) (.mem false (some 2) none 0 8)) ∧
    decodeExact [0xff, 0x75, 0x88] = some (.pushFrame (-120)) := by
  decide +kernel

/-- Other registers, widths, selectors and truncated encodings are rejected. -/
theorem interpreterForms_limits :
    decodeExact [0xc1, 0xe8, 13] = none ∧ decodeExact [0x41, 0xc1, 0xe8, 31] = none ∧
    decodeExact [0xc1, 0xe3, 6] = none ∧ decodeExact [0xf7, 0xd1] = none ∧
    decodeExact [0x0f, 0x45, 0x00] = none ∧
    decodeExact [0x69, 0x00, 1, 0, 0, 0] = none ∧ decodeExact [0x6b, 0xc0, 24] = none ∧
    decodeExact [0xff, 0x50, 0x20] = none ∧ decodeExact [0x6a] = none ∧
    decodeExact [0x66, 0x0f, 0xc6, 0xca, 0] = none ∧
    decodeExact [0x66, 0x0f, 0xd6, 0xc0] = none ∧ decodeExact [0x0f, 0x17, 0xc0] = none ∧
    decodeExact [0x19, 0xc8] = none ∧ decodeExact [0x3a, 0xc1] = none ∧
    decodeExact [0xff, 0x75, 0] = none := by
  decide +kernel

/-- A doubleword fill leaves every byte outside its span alone. -/
theorem repeatDword_outside (m : Memory) (a v x : Word) (count : Nat)
    (out : 4 * count ≤ (x - a).toNat) : repeatDword m a count v x = m x :=
  ite_eq_right (Nat.not_lt.mpr out)

/-- Subtracting a register and the carry from the same register leaves the
low half all ones exactly when the carry was set. -/
theorem sbb32_self (s : State) (n d : Nat) (carry : Bool) (known : s.flags.test 2 = some carry) :
    execute (.sbb32 d d) n s = some { s with
      pc := s.pc + BitVec.ofNat 64 n
      flags := .unknown
      regs := put s.regs d (if carry then 0xffffffff else 0) } := by
  have eq (borrow : Word) : s.regs d - (s.regs d + borrow) = -borrow := by
    rw [← BitVec.sub_sub, BitVec.sub_self, BitVec.zero_sub]
  cases carry <;>
    simp only [execute, known, write, eq, bind, Option.bind] <;> rfl

end BtcLean.Impl.ISA.X86
