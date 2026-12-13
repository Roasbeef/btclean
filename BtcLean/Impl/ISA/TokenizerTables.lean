import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.RV64.Fetch
import BtcLean.Impl.Btcd.RiscV.OpcodeTable
import BtcLean.Script.OpSuccess

/-!
  # The fork's linked opcode and OP_SUCCESS tables

  The Go record has a byte at offset zero and a signed 64-bit width at
  offset 24. We check the fields directly in the two linked data images.
  A live caller supplies the initialized table pointer separately.

  Checked claims:
  * Each of the 256 records returns its index and the framing word for
    the Lean token reader on each target.
  * Any in-bounds word, including the name fields, matches the image.
  * The scanner's byte at that index encodes the BIP342 predicate.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 8192

/-- Address of a fork opcode record, indexed by the zero-extended opcode. -/
def record (base : Word) (op : UInt8) : Word :=
  base + op.toBitVec.zeroExtend 64 * 32

/-- Every byte of every record is mapped at its linked address. -/
def RecordsMapped (base : Word) (records : Array (BitVec 256)) (m : Memory) : Prop :=
  ∀ i, i < records.size → ∀ j, j < 32 →
    m (base + BitVec.ofNat 64 (i * 32) + BitVec.ofNat 64 j) =
      (records[i]! >>> (8 * j)).truncate 8

private theorem read_word (m : Memory) (a : Word) (bits : BitVec 256)
    (h : ∀ j : Nat, j < 8 → m (a + BitVec.ofNat 64 j) = (bits >>> (8 * j)).truncate 8) :
    readLE m a 8 = bits.truncate 64 := by
  simp (config := { decide := true }) only [readLE, h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- A word within a live opcode record comes from the corresponding
eight bytes of the pinned image, including either half of the name. -/
theorem RecordsMapped.read {base : Word} {records : Array (BitVec 256)} {m : Memory}
    (mapped : RecordsMapped base records m) (op : UInt8) (size : records.size = 256)
    (off : Nat) (fits : off + 8 ≤ 32) :
    readLE m (record base op + BitVec.ofNat 64 off) 8 =
      (records[op.toNat]! >>> (8 * off)).truncate 64 := by
  have expand : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.toNat_ofNat]
  have bound := op.toNat_lt
  have bytes := mapped op.toNat (by omega)
  rw [BitVec.ofNat_mul, ← expand] at bytes
  apply read_word
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.shiftRight_add, ← Nat.left_distrib]
  exact bytes (off + j) (by omega)

/-- The fields that Next and ScriptHasOpSuccess read in a running process. -/
def LiveTables (m : Memory) (slot base success : Word) : Prop :=
  readLE m slot 8 = base ∧ ∀ op : UInt8,
    m (record base op) = op.toBitVec ∧
    readLE m (record base op + 24) 8 = OpcodeTable.width op ∧
    m (success + op.toBitVec.zeroExtend 64) = if Script.isOpSuccess op then 1 else 0

private theorem tables {m : Memory} {slot base success : Word}
    {records : Array (BitVec 256)} {hits : Array (BitVec 8)}
    (ptr : readLE m slot 8 = base)
    (mapped : RecordsMapped base records m) (flags : Text.Mapped success hits m)
    (size : records.size = 256) (length : hits.size = 256)
    (check : ∀ h l : Fin 16, let op := UInt8.ofNat (16 * h.val + l.val)
      let bits := records[op.toNat]!
      bits.truncate 8 = op.toBitVec ∧
      (bits >>> 192).truncate 64 = OpcodeTable.width op ∧
      hits[op.toNat]! = if Script.isOpSuccess op then 1 else 0) :
    LiveTables m slot base success := by
  refine ⟨ptr, ?_⟩
  intro op
  have bound := op.toNat_lt
  let h : Fin 16 := ⟨op.toNat / 16, by omega⟩
  let l : Fin 16 := ⟨op.toNat % 16, by omega⟩
  have combine : 16 * h.val + l.val = op.toNat := Nat.div_add_mod _ _
  have fields := check h l
  rw [combine, UInt8.ofNat_toNat] at fields
  obtain ⟨value, width, hit⟩ := fields
  have expand : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.toNat_ofNat]
  have bytes := mapped op.toNat (by omega)
  rw [BitVec.ofNat_mul, ← expand] at bytes
  have atRecord : ∀ j : Nat, j < 32 → m (record base op + BitVec.ofNat 64 j) =
      (records[op.toNat]! >>> (8 * j)).truncate 8 := bytes
  refine ⟨?_, (mapped.read op size 24 (by decide)).trans width, ?_⟩
  · have first : m (record base op) = records[op.toNat]!.truncate 8 := by
      simpa using atRecord 0 (by decide)
    exact first.trans value
  · rw [expand]
    exact (flags op.toNat (by omega)).trans hit

/-- After package initialization, the two linked RV64 tables supply the
opcode, framing width and OP_SUCCESS byte for every possible opcode. -/
theorem live_rv64 {m : Memory}
    (ptr : readLE m btcdRV64Slot 8 = btcdRV64OpcodesBase)
    (mapped : RecordsMapped btcdRV64OpcodesBase btcdRV64Opcodes m)
    (flags : Text.Mapped btcdRV64SuccessBase btcdRV64Success m) :
    LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
  tables ptr mapped flags (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- After package initialization, the two linked AMD64 tables supply the
opcode, framing width and OP_SUCCESS byte for every possible opcode. -/
theorem live_amd64 {m : Memory}
    (ptr : readLE m btcdAMD64Slot 8 = btcdAMD64OpcodesBase)
    (mapped : RecordsMapped btcdAMD64OpcodesBase btcdAMD64Opcodes m)
    (flags : Text.Mapped btcdAMD64SuccessBase btcdAMD64Success m) :
    LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
  tables ptr mapped flags (by decide +kernel) (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.Tokenizer
