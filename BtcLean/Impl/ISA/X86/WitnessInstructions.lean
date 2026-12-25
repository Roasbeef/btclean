import BtcLean.Impl.ISA.CoreWitnessImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.Direction

/-!
  # Instructions of the x86-64 witness code

  VerifyWitnessProgram, ExecuteWitnessScript and the witness branch of
  VerifyScript use a few instructions that the other functions do not.

  Checked claims:
  * These instructions decode at their linked offsets.
  * The decoder rejects forms with other registers or operands.
  * Each new instruction reads and writes what the listing says.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536 in
/-- The error pointer is pushed from the frame, and VerifyScript pushes a
zero for a direct program and a one for a nested one. -/
theorem witnessPush_decode :
    decodeAt coreAMD64ExecuteWitnessScript 764 = some (.pushFrame (-0x78), 3) ∧
    decodeAt coreAMD64VerifyScript 1990 = some (.pushImm 0, 2) ∧
    decodeAt coreAMD64VerifyScript 3377 = some (.pushImm 1, 2) := by decide +kernel

set_option maxRecDepth 65536 in
/-- The digest comparison and the digest copy of VerifyWitnessProgram. -/
theorem witnessDigest_decode :
    decodeAt coreAMD64VerifyWitnessProgram 773 = some (.movdqaFrame 1 (-0x240), 8) ∧
    decodeAt coreAMD64VerifyWitnessProgram 915 =
      some (.xor true (.reg 1) (.mem false (some 2) none 0 0), 3) ∧
    decodeAt coreAMD64VerifyWitnessProgram 918 =
      some (.xor true (.reg 0) (.mem false (some 2) none 0 8), 4) := by decide +kernel

set_option maxRecDepth 65536 in
/-- The rest of VerifyWitnessProgram and the byte comparison of the nested
program in VerifyScript. -/
theorem witnessRest_decode :
    decodeAt coreAMD64VerifyWitnessProgram 1541 = some (.callReg 10, 3) ∧
    decodeAt coreAMD64VerifyWitnessProgram 1948 = some (.repStosd, 2) ∧
    decodeAt coreAMD64VerifyWitnessProgram 2407 = some (.cmov 3 0 (.reg 15), 4) ∧
    decodeAt coreAMD64VerifyWitnessProgram 2551 = some (.sbbSelf false 0, 2) ∧
    decodeAt coreAMD64VerifyScript 3308 =
      some (.cmpRegByte 8 (.mem false (some 6) (some 2) 0 (-1)), 5) := by decide +kernel

/-- The immediate and the displacement are signed. A subtraction with a
borrow needs equal registers, a byte comparison needs a memory operand and
a low register byte, and the aligned load needs RBP without an index. -/
theorem witness_forms :
    decodeExact [0x6a, 0xff] = some (.pushImm (-1)) ∧ decodeExact [0x6a] = none ∧
    decodeExact [0x66, 0x6a, 0] = none ∧ decodeExact [0x68, 0, 0, 0, 0] = none ∧
    decodeExact [0x19, 0xc0] = some (.sbbSelf false 0) ∧
    decodeExact [0x4d, 0x19, 0xc0] = some (.sbbSelf true 8) ∧
    decodeExact [0x19, 0xc8] = none ∧ decodeExact [0x1b, 0xc0] = none ∧
    decodeExact [0x3a, 0x06] = some (.cmpRegByte 0 (.mem false (some 6) none 0 0)) ∧
    decodeExact [0x3a, 0x26] = none ∧ decodeExact [0x3a, 0xc1] = none ∧
    decodeExact [0x66, 0x0f, 0x6f, 0x4d, 0xf0] = some (.movdqaFrame 1 (-16)) ∧
    decodeExact [0x66, 0x0f, 0x6f, 0x4c, 0x05, 0xf0] = none ∧
    decodeExact [0xf3, 0xab] = some .repStosd ∧ decodeExact [0xf2, 0xab] = none ∧
    decodeExact [0xab] = none := by decide +kernel

variable {s : State} {v : Word}

/-- A pushed constant fills one word below the stack. -/
theorem pushImm_execute : ∃ t, execute (.pushImm v) 2 s = some t ∧ t.pc = s.pc + 2 ∧
    t.regs 4 = s.regs 4 - 8 ∧ (∀ i, i ≠ 4 → t.regs i = s.regs i) ∧ t.flags = s.flags ∧
    t.mem = storeLE 8 s.mem (s.regs 4 - 8) v :=
  ⟨_, rfl, rfl, rfl, fun i hi => by simp only [put_apply, ite_eq_right hi], rfl, rfl⟩

/-- The doubleword fill writes the low half of RAX at every multiple of
four. -/
theorem repeatHalf_byte {m : Btcd.RiscV.Memory} {a : Word} {count i j : Nat} (lt : i < count)
    (part : j < 4) (small : 4 * count ≤ 2 ^ 64) :
    repeatHalf m a count v (a + BitVec.ofNat 64 (4 * i + j)) = (v >>> (8 * j)).truncate 8 := by
  have offset : (a + BitVec.ofNat 64 (4 * i + j) - a).toNat = 4 * i + j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [repeatHalf, offset, show 4 * i + j < 4 * count by omega, ↓reduceIte,
    show (4 * i + j) % 4 = j by omega]

/-- It leaves every other byte alone. -/
theorem repeatHalf_out {m : Btcd.RiscV.Memory} {a x : Word} {count : Nat}
    (out : 4 * count ≤ (x - a).toNat) : repeatHalf m a count v x = m x := by
  simp only [repeatHalf, Nat.not_lt.mpr out, ↓reduceIte]

/-- After a comparison a register minus itself with borrow is a mask. -/
theorem sbbSelf_execute {w w' : Bool} {d : Nat} {x y : Word} (flags : s.flags = .compare w x y) :
    ∃ t, execute (.sbbSelf w' d) 2 s = some t ∧ t.mem = s.mem ∧
      t.regs d = resize w' (if (resize w x).toNat < (resize w y).toNat then -1 else 0) := by
  have borrow : s.flags.test 2 =
      some (decide ((resize w x).toNat < (resize w y).toNat)) := by rw [flags]; rfl
  simp only [execute, borrow]
  exact ⟨_, rfl, rfl, by simp only [put_apply, ↓reduceIte, decide_eq_true_eq]⟩

end BtcLean.Impl.ISA.X86
