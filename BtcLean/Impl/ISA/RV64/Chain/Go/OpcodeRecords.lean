import BtcLean.Impl.ISA.BlockImages.BtcdSigOpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.TokenLibrary
import BtcLean.Impl.ISA.Symbolic.Solve
import BtcLean.Impl.ISA.TokenizerTables

/-!
  # The table of the opcodes in btcd's memory

  The package txscript has an array with a record of 32 bytes for each opcode: the
  opcode, its name as a string and its width. A variable points to the array.

  Checked claims:
  * `OpcodeRecords.value`, `OpcodeRecords.width` and `OpcodeRecords.name`: the fields of a record.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE OpcodeTable.width)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (RecordsMapped)

/-- The table and the type of an error of the package are in memory. -/
structure OpcodeRecords (G : Program) (S : Given) : Prop where
  /-- The variable can be read. -/
  slot_shown : Shown G.p.readable 8 (0xa87048#64, 8)
  /-- No function changes it. -/
  slot_own : Within S.I (0xa87048#64, 8)
  /-- It points to the array. -/
  slot : readLE S.start 0xa87048#64 8 = 0xa84c60#64
  /-- The array can be read. -/
  shown : Shown G.p.readable 8 (0xa84c60#64, 8192)
  /-- No function changes it. -/
  own : Within S.I (0xa84c60#64, 8192)
  /-- Its bytes are those of the binary. -/
  mapped : RecordsMapped 0xa84c60#64 btcdRV64Opcodes S.start
  /-- The type `txscript.Error`. -/
  error : Constant S btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType

/-- The address of the record of an opcode. -/
def opcodeRecord (op : UInt8) : Word := 0xa84c60#64 + BitVec.ofNat 64 (32 * op.toNat)

variable {G : Program} {S : Given}

/-- The record lies in the array. -/
theorem opcodeRecord_part (op : UInt8) : Part (opcodeRecord op, 32) (0xa84c60#64, 8192) :=
  Part.at_ (s := (0xa84c60#64, 8192)) _ _ (by
    have := op.toNat_lt
    rw [BitVec.toNat_ofNat]
    dsimp only
    omega)

/-- The record can be read. -/
theorem OpcodeRecords.record (h : OpcodeRecords G S) (op : UInt8) :
    Shown G.p.readable 8 (opcodeRecord op, 32) := by
  have := op.toNat_lt
  refine ⟨?_, h.shown.read.field (32 * op.toNat) 32 (by omega)⟩
  dsimp only
  rw [opcodeRecord, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem each {P : UInt8 → Prop}
    (check : ∀ h l : Fin 16, P (UInt8.ofNat (16 * h.val + l.val))) (op : UInt8) : P op := by
  have bound := op.toNat_lt
  have := check ⟨op.toNat / 16, by omega⟩ ⟨op.toNat % 16, by omega⟩
  rwa [Nat.div_add_mod, UInt8.ofNat_toNat] at this

private theorem fields : ∀ op : UInt8,
    (btcdRV64Opcodes[op.toNat]!).truncate 8 = op.toBitVec ∧
    (btcdRV64Opcodes[op.toNat]! >>> 192).truncate 64 = OpcodeTable.width op ∧
    Named ((btcdRV64Opcodes[op.toNat]! >>> 64).truncate 64)
      ((btcdRV64Opcodes[op.toNat]! >>> 128).truncate 64) :=
  each (by unfold Named; decide +kernel)

private theorem record_eq (op : UInt8) : opcodeRecord op = Tokenizer.record 0xa84c60#64 op := by
  rw [opcodeRecord, Tokenizer.record]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := op.toNat_lt
  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth,
    UInt8.toNat_toBitVec, BitVec.ofNat_eq_ofNat]
  omega

/-- The width in the record. -/
theorem OpcodeRecords.width (h : OpcodeRecords G S) (op : UInt8) :
    readLE S.start (opcodeRecord op + 24#64) 8 = OpcodeTable.width op := by
  rw [record_eq]
  exact (h.mapped.read op (by decide +kernel) 24 (by decide)).trans (fields op).2.1

/-- The name in the record. -/
theorem OpcodeRecords.name (h : OpcodeRecords G S) (op : UInt8) :
    Named (readLE S.start (opcodeRecord op + 8#64) 8)
      (readLE S.start (opcodeRecord op + 16#64) 8) := by
  rw [record_eq]
  have one := h.mapped.read op (by decide +kernel) 8 (by decide)
  have two := h.mapped.read op (by decide +kernel) 16 (by decide)
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, one,
    show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, two]
  exact (fields op).2.2

/-- The opcode in the record. -/
theorem OpcodeRecords.value (h : OpcodeRecords G S) (op : UInt8) :
    S.start (opcodeRecord op) = op.toBitVec := by
  have size : btcdRV64Opcodes.size = 256 := by decide +kernel
  have first := h.mapped op.toNat (by rw [size]; exact op.toNat_lt) 0 (by decide)
  rw [BitVec.add_zero, Nat.mul_comm, Nat.mul_zero, BitVec.ushiftRight_zero] at first
  exact first.trans (fields op).1

end BtcLean.Impl.ISA.RV64.Go
