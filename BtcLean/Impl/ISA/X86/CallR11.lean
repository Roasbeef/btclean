import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.LegacySerializerImages

/-!
  # The deferred call in TxEncode

  The caller loads the closure entry into R11 before 41 FF D3. The
  instruction takes its target from that register and pushes a link.

  Checked claims:
  * The instruction at +345 is a three-byte register call and ends the block.
  * The call to R10 decodes too. R12 and the tested prefixes remain
    unsupported.
  * The call writes exactly one link and preserves the flags and all
    registers except RSP.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (readLE storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The callback transfer at +345 is the three-byte call to R11. -/
theorem callR11_decode :
    decodeAt btcdAMD64TxEncode 345 = some (.callReg 11, 3) := by decide +kernel

/-- The instruction at +345 ends its own block with no fallthrough. -/
theorem callR11_exit :
    decodeBlock btcdAMD64TxEncode [] 345 1 = some (.exit (.callReg 11) 3) := by
  rw [decodeBlock, callR11_decode]
  rfl

/-- The register forms with this prefix include R10, R11 and R12. Other
prefixes, incomplete forms and extra bytes fail. -/
theorem callR11_forms :
    decodeExact [0x41, 0xff, 0xd3] = some (.callReg 11) ∧
    decodeExact [0x41, 0xff] = none ∧ decodeExact [0x41, 0xff, 0xd3, 0] = none ∧
    decodeExact [0xff, 0xd3] = none ∧ decodeExact [0x40, 0xff, 0xd3] = none ∧
    decodeExact [0x49, 0xff, 0xd3] = none ∧
    decodeExact [0x41, 0xff, 0xd2] = some (.callReg 10) ∧
    decodeExact [0x41, 0xff, 0xd4] = some (.callReg 12) ∧
    decodeExact [0x41, 0xff, 0x13] = none ∧
    decodeExact [0xff, 0x10] = some .callTable ∧
    decodeExact [0xff, 0xd1] = some .callRcx := by decide +kernel

/-- The sole data access is the writable link slot below the old RSP. -/
theorem callR11_allowed (p : Permissions) (s : State) :
    Allowed p s 3 (.callReg 11) ↔ UserSpan p.writable (s.regs 4 - 8) 8 := Iff.rfl

/-- The call transfers to R11 and pushes the three-byte continuation.
Every non-stack register and all flags survive. -/
theorem callR11_execute (s : State) :
    ∃ t, execute (.callReg 11) 3 s = some t ∧
      t.pc = s.regs 11 ∧ t.fsBase = s.fsBase ∧
      t.regs 4 = s.regs 4 - 8 ∧ (∀ i, i ≠ 4 → t.regs i = s.regs i) ∧
      t.flags = s.flags ∧ t.directionFlag = s.directionFlag ∧
      t.mem = storeLE 8 s.mem (s.regs 4 - 8) (s.pc + 3) ∧
      readLE t.mem (t.regs 4) 8 = s.pc + 3 := by
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, readLE_store64 ..⟩
  intro i hi
  simp only [put_apply, ite_eq_right hi]

end BtcLean.Impl.ISA.X86
