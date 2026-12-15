import BtcLean.Impl.ISA.X86.CmpByteReg
import BtcLean.Impl.ISA.LegacyImages

/-!
  # The separator byte comparison in removeOpcodeRaw

  The linked caller reads the opcode stored in the tokenizer table.
  Its comparison uses only the low byte of R8 and one byte at RDX.

  Checked claims:
  * The three linked bytes select this exact unaligned byte read.
  * Other REX prefixes and addressing forms remain unsupported.
  * The resulting equality test compares just those two low bytes.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The actual instruction at byte 224 compares the opcode to R8B. -/
theorem cmpSeparator_decode :
    decodeAt btcdAMD64RemoveOpcodeRaw 224 =
      some (.cmpByteReg (.mem false (some 2) none 0 0) 8, 3) :=
  by decide +kernel

/-- The accepted sequence is exact. It cannot absorb an extra byte,
a prefix, a register operand or even a zero displacement. -/
theorem cmpSeparator_forms :
    decodeExact [0x44, 0x38, 0x02] = some (.cmpByteReg (.mem false (some 2) none 0 0) 8) ∧
    decodeExact [0x44, 0x38] = none ∧ decodeExact [0x44, 0x38, 0x02, 0] = none ∧
    decodeExact [0x44, 0x38, 0xc2] = none ∧ decodeExact [0x44, 0x38, 0x01] = none ∧
    decodeExact [0x44, 0x38, 0x0a] = none ∧ decodeExact [0x44, 0x38, 0x42, 0] = none ∧
    decodeExact [0x44, 0x38, 0x04, 0x22] = none ∧
    decodeExact [0x40, 0x38, 0x02] = none ∧ decodeExact [0x45, 0x38, 0x02] = none ∧
    decodeExact [0x4c, 0x38, 0x02] = none ∧ decodeExact [0x66, 0x44, 0x38, 0x02] = none ∧
    decodeExact [0x64, 0x44, 0x38, 0x02] = none ∧
    decodeExact [0x38, 0x02] = some (.cmpByteReg (.mem false (some 2) none 0 0) 0) :=
  by decide +kernel

/-- A checked comparison reads one byte through RDX, advances by
three and sets ZF from the equality of just the two low bytes. -/
theorem cmpSeparator_step (p : Permissions) (s : State) :
    let op := Instruction.cmpByteReg (.mem false (some 2) none 0 0) 8
    (Allowed p s 3 op ↔ UserSpan p.readable (s.regs 2) 1) ∧
    execute op 3 s = some { s with
      pc := s.pc + 3
      flags := .compare true (readLE s.mem (s.regs 2) 1 <<< 56) (s.regs 8 <<< 56) } ∧
    (Flags.compare true (readLE s.mem (s.regs 2) 1 <<< 56) (s.regs 8 <<< 56)).test 4 =
      some ((readLE s.mem (s.regs 2) 1).truncate 8 == (s.regs 8).truncate 8) := by
  refine ⟨?_, ?_, (cmpByteReg_flags _ _).1⟩
  · simp [Allowed, Operand.permitted, addressOf]
  simp [execute, addressOf, byteSource]

end BtcLean.Impl.ISA.X86
