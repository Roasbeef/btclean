import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.LegacySerializerImages

/-!
  # Register calls to the selected writer

  The exact FF D2 encoding calls RDX. It shares the register call semantics
  with R11, but its two-byte length produces a different return address.

  Checked claims:
  * The measured call sites each decode to a two-byte call through RDX.
  * The original RCX and R11 encodings retain their own targets.
  * The caller supplies one writable word for the continuation.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (readLE storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The three transaction body sites select RDX and consume two bytes. -/
theorem callRdx_decode :
    decodeAt btcdAMD64TxEncodeBody 137 = some (.callReg 2, 2) ∧
    decodeAt btcdAMD64TxEncodeBody 253 = some (.callReg 2, 2) ∧
    decodeAt btcdAMD64TxEncodeBody 769 = some (.callReg 2, 2) := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- The outpoint, input and output helper sites all select RDX. -/
theorem callRdx_records :
    decodeAt btcdAMD64WriteOutPointBuf 64 = some (.callReg 2, 2) ∧
    decodeAt btcdAMD64WriteOutPointBuf 116 = some (.callReg 2, 2) ∧
    decodeAt btcdAMD64WriteTxInBuf 188 = some (.callReg 2, 2) ∧
    decodeAt btcdAMD64WriteTxOutBuf 107 = some (.callReg 2, 2) := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- Both length helpers use the same two-byte writer call. -/
theorem callRdx_lengths :
    decodeAt btcdAMD64WriteVarIntBuf 72 = some (.callReg 2, 2) ∧
    decodeAt btcdAMD64WriteVarIntBuf 140 = some (.callReg 2, 2) ∧
    decodeAt btcdAMD64WriteVarIntBuf 208 = some (.callReg 2, 2) ∧
    decodeAt btcdAMD64WriteVarIntBuf 284 = some (.callReg 2, 2) ∧
    decodeAt btcdAMD64WriteVarIntBuf 337 = some (.callReg 2, 2) ∧
    decodeAt btcdAMD64WriteVarBytesBuf 104 = some (.callReg 2, 2) := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- Both binary writer sites use the two-byte transfer to RDX. -/
theorem callRdx_binary :
    decodeAt btcdAMD64BinaryWrite 213 = some (.callReg 2, 2) ∧
    decodeAt btcdAMD64BinaryWrite 765 = some (.callReg 2, 2) := by
  decide +kernel

/-- The first transaction body call ends its block without falling through. -/
theorem callRdx_exit :
    decodeBlock btcdAMD64TxEncodeBody [] 137 1 = some (.exit (.callReg 2) 2) := by
  rw [decodeBlock, callRdx_decode.1]
  rfl

/-- Only the selected two-byte RDX call was added. Its adjacent encodings,
prefixes and incomplete forms keep their own exact results. -/
theorem callRdx_forms :
    decodeRestricted [0xff, 0xd2] = none ∧
    decodeExact [0xff, 0xd2] = some (.callReg 2) ∧
    decodeExact [0xff, 0xd1] = some .callRcx ∧
    decodeExact [0x41, 0xff, 0xd3] = some (.callReg 11) ∧
    decodeExact [0xff, 0x10] = some .callTable ∧
    decodeExact [0xff, 0xd3] = none ∧ decodeExact [0xff, 0xd0] = some (.callReg 0) ∧
    decodeExact [0xff] = none ∧ decodeExact [0xff, 0xd2, 0] = none ∧
    decodeExact [0x66, 0xff, 0xd2] = none ∧ decodeExact [0x64, 0xff, 0xd2] = none ∧
    decodeExact [0x48, 0xff, 0xd2] = none ∧
    decodeExact [0x41, 0xff, 0xd2] = some (.callReg 10) ∧
    decodeExact [0x3e, 0xff, 0xd2] = none ∧ decodeExact [0xff, 0x12] = none := by
  decide +kernel

/-- The sole data access is the writable link slot below the old RSP. -/
theorem callRdx_allowed (p : Permissions) (s : State) :
    Allowed p s 2 (.callReg 2) ↔ UserSpan p.writable (s.regs 4 - 8) 8 := Iff.rfl

/-- The call transfers to RDX and pushes the two-byte continuation.
Every non-stack register and all flags survive. -/
theorem callRdx_execute (s : State) :
    ∃ t, execute (.callReg 2) 2 s = some t ∧
      t.pc = s.regs 2 ∧ t.fsBase = s.fsBase ∧
      t.regs 4 = s.regs 4 - 8 ∧ (∀ i, i ≠ 4 → t.regs i = s.regs i) ∧
      t.flags = s.flags ∧ t.directionFlag = s.directionFlag ∧
      t.mem = storeLE 8 s.mem (s.regs 4 - 8) (s.pc + 2) ∧
      readLE t.mem (t.regs 4) 8 = s.pc + 2 := by
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, readLE_store64 ..⟩
  intro i hi
  simp only [put_apply, ite_eq_right hi]

end BtcLean.Impl.ISA.X86
