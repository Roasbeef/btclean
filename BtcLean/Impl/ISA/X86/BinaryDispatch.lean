import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.BinaryWriterImages

/-!
  # The uint32 switches and the little-endian writer call

  Checked claims:
  * Both linked switches use the measured shift of EDX by nineteen.
  * Only the low 32 bits enter the shift and the result clears the high half.
  * The three-byte R8 call pushes its continuation at +1187.
  * The tested adjacent forms retain their previous decode results.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (readLE storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- Both binary helpers shift the same low type hash before masking. -/
theorem shrEdx19_decode :
    decodeAt btcdAMD64BinaryDataSize 22 = some (.shrEdx19, 3) ∧
    decodeAt btcdAMD64BinaryFast 119 = some (.shrEdx19, 3) := by decide +kernel

/-- The selected shift has the observed width, register and immediate.
The earlier ECX shift still decodes. -/
theorem shrEdx19_forms :
    decodeExact [0xc1, 0xea, 0x13] = some .shrEdx19 ∧
    decodeExact [0xc1, 0xe9, 0x03] = some .shrEcx3 ∧
    decodeExact [0xc1, 0xea, 0x12] = none ∧ decodeExact [0xc1, 0xea, 0x14] = none ∧
    decodeExact [0xc1, 0xe9, 0x13] = none ∧ decodeExact [0xc1, 0xeb, 0x13] = none ∧
    decodeExact [0xc1, 0xe2, 0x13] = none ∧ decodeExact [0xc1, 0x2a, 0x13] = none ∧
    decodeExact [0xc1, 0xea] = none ∧ decodeExact [0xc1, 0xea, 0x13, 0] = none ∧
    decodeExact [0x48, 0xc1, 0xea, 0x13] = some (.shr (.reg 2) 19) := by decide +kernel

/-- The shift writes only EDX, zero-extending into RDX, and models
the result's zero flag without touching data memory. -/
theorem shrEdx19_execute (p : Permissions) (s : State) :
    let x := ((s.regs 2).truncate 32).zeroExtend 64 >>> 19
    Allowed p s 3 .shrEdx19 ∧
      execute .shrEdx19 3 s = some {s with
        pc := s.pc + 3
        regs := put s.regs 2 x
        flags := .shift x} := ⟨True.intro, rfl⟩

set_option maxRecDepth 65536 in
/-- The method transfer at +1184 is the three-byte call to R8. -/
theorem callR8_decode :
    decodeAt btcdAMD64BinaryFast 1184 = some (.callReg 8, 3) := by decide +kernel

/-- The instruction at +1184 ends its own block with no fallthrough. -/
theorem callR8_exit :
    decodeBlock btcdAMD64BinaryFast [] 1184 1 = some (.exit (.callReg 8) 3) := by
  rw [decodeBlock, callR8_decode]
  rfl

/-- The fast uint32 method uses R8. Other linked register
calls retain their identities and the tested neighbors are rejected. -/
theorem callR8_forms :
    decodeExact [0x41, 0xff, 0xd0] = some (.callReg 8) ∧
    decodeExact [0x41, 0xff, 0xd3] = some (.callReg 11) ∧
    decodeExact [0xff, 0xd1] = some .callRcx ∧ decodeExact [0xff, 0xd2] = some (.callReg 2) ∧
    decodeExact [0xff, 0xd0] = some (.callReg 0) ∧ decodeExact [0xff, 0xd3] = none ∧
    decodeExact [0x41, 0xff] = none ∧ decodeExact [0x41, 0xff, 0xd0, 0] = none ∧
    decodeExact [0x41, 0xff, 0xd1] = none ∧
    decodeExact [0x41, 0xff, 0xd2] = some (.callReg 10) ∧
    decodeExact [0x49, 0xff, 0xd0] = none ∧ decodeExact [0x41, 0xff, 0x10] = none := by
  decide +kernel

/-- The sole data access is the writable link slot below the old RSP. -/
theorem callR8_allowed (p : Permissions) (s : State) :
    Allowed p s 3 (.callReg 8) ↔ UserSpan p.writable (s.regs 4 - 8) 8 := Iff.rfl

/-- The call transfers to R8 and pushes the three-byte continuation.
Every non-stack register and all flags survive. -/
theorem callR8_execute (s : State) :
    ∃ t, execute (.callReg 8) 3 s = some t ∧
      t.pc = s.regs 8 ∧ t.fsBase = s.fsBase ∧
      t.regs 4 = s.regs 4 - 8 ∧ (∀ i, i ≠ 4 → t.regs i = s.regs i) ∧
      t.flags = s.flags ∧ t.directionFlag = s.directionFlag ∧
      t.mem = storeLE 8 s.mem (s.regs 4 - 8) (s.pc + 3) ∧
      readLE t.mem (t.regs 4) 8 = s.pc + 3 := by
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, readLE_store64 ..⟩
  intro i hi
  simp only [put_apply, ite_eq_right hi]

end BtcLean.Impl.ISA.X86
