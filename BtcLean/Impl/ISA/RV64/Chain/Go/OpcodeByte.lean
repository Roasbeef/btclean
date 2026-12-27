import BtcLean.Impl.ISA.RV64.Chain.Go.OpcodeRecords

/-!
  # The opcode in a record of btcd's opcode table

  Checked claims:
  * `OpcodeRecords.first`, `OpcodeRecords.byte`: the instruction `lbu` loads the opcode from
    its record.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE readByte)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given}

/-- The first byte of the record can be read. -/
theorem OpcodeRecords.first (h : OpcodeRecords G S) (op : UInt8) :
    Shown G.p.readable 1 (opcodeRecord op, 1) := by
  have := (h.record op).read.field 0 1 (Nat.one_le_ofNat)
  rw [show (opcodeRecord op, 32).1 + BitVec.ofNat 64 0 = opcodeRecord op from
    BitVec.add_zero _] at this
  exact ⟨Nat.mod_one _, this⟩

/-- Its value. -/
theorem OpcodeRecords.byte (h : OpcodeRecords G S) (op : UInt8) :
    readLE S.start (opcodeRecord op) 1 = BitVec.ofNat 64 op.toNat := by
  have lt := op.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [readByte, h.value op, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.toNat_ofNat]

end BtcLean.Impl.ISA.RV64.Go
