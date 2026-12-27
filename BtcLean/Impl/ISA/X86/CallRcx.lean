import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.LegacySerializerImages

/-!
  # The callback call in DoubleHashRaw

  The caller loads the closure entry into RCX before FF D1. The
  instruction takes its target from that register and pushes a link.

  Checked claims:
  * The instruction at +163 is a two-byte register call and ends the block.
  * The restricted decoder rejects the adjacent registers and tested prefixes.
  * The call writes exactly one link and preserves the flags and all
    registers except RSP.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (readLE storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The callback transfer at +163 is the unprefixed two-byte call to RCX. -/
theorem callRcx_decode :
    decodeAt btcdAMD64DoubleHashRaw 163 = some (.callRcx, 2) := by decide +kernel

/-- The instruction at +163 ends its own block with no fallthrough. -/
theorem callRcx_exit :
    decodeBlock btcdAMD64DoubleHashRaw [] 163 1 = some (.exit .callRcx 2) := by
  rw [decodeBlock, callRcx_decode]
  rfl

/-- The restricted decoder rejects both adjacent call operands. The extended
decoder retains the RCX target and rejects the tested prefixes and truncation.
The existing memory call and register jump retain their meanings. -/
theorem callRcx_forms :
    decodeExact [0xff, 0xd1] = some .callRcx ∧
    decodeExact [0xff] = none ∧ decodeExact [0xff, 0xd1, 0] = none ∧
    decodeExact [0x66, 0xff, 0xd1] = none ∧ decodeExact [0x64, 0xff, 0xd1] = none ∧
    decodeExact [0x48, 0xff, 0xd1] = none ∧ decodeExact [0x41, 0xff, 0xd1] = none ∧
    decodeExact [0x3e, 0xff, 0xd1] = none ∧ decodeExact [0xff, 0xd0] = some (.callReg 0) ∧
    decodeRestricted [0xff, 0xd3] = none ∧ decodeRestricted [0xff, 0xd1] = some .callRcx ∧
    decodeRestricted [0xff, 0xd2] = none ∧ decodeExact [0xff, 0xd2] ≠ some .callRcx ∧
    decodeExact [0xff, 0x11] = none ∧
    decodeExact [0xff, 0x10] = some .callTable ∧
    decodeExact [0xff, 0xe1] = some (.jmpReg 1) := by decide +kernel

/-- The sole data access is the writable link slot below the old RSP. -/
theorem callRcx_allowed (p : Permissions) (s : State) :
    Allowed p s 2 .callRcx ↔ UserSpan p.writable (s.regs 4 - 8) 8 := Iff.rfl

/-- The call transfers to RCX and pushes the two-byte continuation.
Every non-stack register and all flags survive. -/
theorem callRcx_execute (s : State) :
    ∃ t, execute .callRcx 2 s = some t ∧
      t.pc = s.regs 1 ∧ t.fsBase = s.fsBase ∧
      t.regs 4 = s.regs 4 - 8 ∧ (∀ i, i ≠ 4 → t.regs i = s.regs i) ∧
      t.flags = s.flags ∧ t.directionFlag = s.directionFlag ∧
      t.mem = storeLE 8 s.mem (s.regs 4 - 8) (s.pc + 2) ∧
      readLE t.mem (t.regs 4) 8 = s.pc + 2 := by
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, readLE_store64 ..⟩
  intro i hi
  simp only [put_apply, ite_eq_right hi]

end BtcLean.Impl.ISA.X86
