import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.LegacySerializerImages

/-!
  # The BtcEncode MOVQ stack store

  The local pointer for the deferred call is initialized with the
  low eight bytes of XMM15. The decoder checks the REX extension,
  addressing mode and source register of this store. WriteTxOut and
  WriteVarBytes use the same store, the latter with its own displacement.

  Checked claims:
  * The instruction at +26 is ten bytes long and ends its block.
  * Neighboring registers, bases and prefixes fail.
  * Only the eight-byte slot at RSP+144 needs write access.
  * Both halves of XMM15 survive and the low word fills that slot.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (readLE storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The ten-byte instruction at +26 writes the low half of XMM15. -/
theorem movqStack_decode :
    decodeAt btcdAMD64TxEncode 26 = some (.movqStack 15 144, 10) :=
  by decide +kernel

/-- The MOVQ stack write terminates the checked block. -/
theorem movqStack_exit :
    decodeBlock btcdAMD64TxEncode [] 26 1 = some (.exit (.movqStack 15 144) 10) := by
  rw [decodeBlock, movqStack_decode]
  rfl

/-- The accepted store needs the exact source and stack base. An extra
byte and a truncated displacement also fail. -/
theorem movqStack_forms :
    decodeExact [0x66, 0x44, 0x0f, 0xd6, 0xbc, 0x24, 0x90, 0, 0, 0] =
      some (.movqStack 15 144) ∧
    decodeExact [0x66, 0x44, 0x0f, 0xd6, 0xbc, 0x24, 0x90, 0, 0] = none ∧
    decodeExact [0x66, 0x44, 0x0f, 0xd6, 0xbc, 0x24, 0x90, 0, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x44, 0x0f, 0xd6, 0xbc, 0x24, 0xa0, 0, 0, 0] =
      some (.movqStack 15 160) ∧
    decodeExact [0x66, 0x44, 0x0f, 0xd6, 0xbc, 0x25, 0x90, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x44, 0x0f, 0xd6, 0xb4, 0x24, 0x90, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x45, 0x0f, 0xd6, 0xbc, 0x24, 0x90, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x0f, 0xd6, 0xbc, 0x24, 0x90, 0, 0, 0] = none ∧
    decodeExact [0x66, 0x44, 0x0f, 0xd6, 0xfc] = none := by decide +kernel

/-- The selected eight-byte slot is the sole data access. -/
theorem movqStack_allowed (p : Permissions) (s : State) :
    Allowed p s 10 (.movqStack 15 144) ↔ UserSpan p.writable (s.regs 4 + 144) 8 := Iff.rfl

/-- MOVQ stores the low half of XMM15 and preserves every register and flag. -/
theorem movqStack_execute (s : State) :
    ∃ t, execute (.movqStack 15 144) 10 s = some t ∧
      t.pc = s.pc + 10 ∧ t.regs = s.regs ∧ t.fsBase = s.fsBase ∧ t.flags = s.flags ∧
      t.mem = storeLE 8 s.mem (s.regs 4 + 144) (s.regs 46) ∧
      readLE t.mem (s.regs 4 + 144) 8 = s.regs 46 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, readLE_store64 ..⟩

end BtcLean.Impl.ISA.X86
