import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterPopCode

/-!
  # What Core's two timelock checks read on x86-64

  CheckLockTime and CheckSequence get the checker and a CScriptNum. They
  read the version, the lock time and the sequence of one input. They change
  only their own stack.

  Checked claims:
  * Stores outside these places keep all values.
  * The address of an input record is computed as in the compiled code.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

/-- The checker at `obj`, its transaction at `tx`, the record of the input
`i` in the table at `rows` and the number at `num`. -/
structure TimelockReads (p : Permissions) (m : Memory) (obj tx rows num : Word) (i : Nat)
    (version lock sequence : BitVec 32) (v : Int) : Prop where
  /-- The checker can be read. -/
  objRead : UserSpan p.readable obj 40
  /-- Its transaction. -/
  txAt : readLE m (obj + 8#64) 8 = tx
  /-- Its input index. -/
  index : readLE m (obj + 20#64) 4 = word i
  /-- The index is small. -/
  small : i < 2 ^ 15
  /-- The transaction can be read. -/
  txRead : UserSpan p.readable tx 56
  /-- The table of the inputs. -/
  rowsAt : readLE m tx 8 = rows
  /-- The version. -/
  versionAt : (readLE m (tx + 48#64) 4).truncate 32 = version
  /-- The lock time. -/
  lockAt : (readLE m (tx + 52#64) 4).truncate 32 = lock
  /-- The sequence can be read. -/
  rowRead : UserSpan p.readable (rows + word (104 * i) + 72#64) 4
  /-- The sequence. -/
  sequenceAt : (readLE m (rows + word (104 * i) + 72#64) 4).truncate 32 = sequence
  /-- The number can be read. -/
  numRead : UserSpan p.readable num 8
  /-- The number. -/
  number : readLE m num 8 = BitVec.ofInt 64 v
  /-- It is not negative. -/
  pos : 0 ≤ v
  /-- It is small. -/
  less : v < 2 ^ 63

variable {p : Permissions} {m heap : Memory} {obj tx rows num : Word} {i : Nat}
  {version lock sequence : BitVec 32} {v : Int} {rs : List (Word × Nat)}

/-- Stores elsewhere change none of these values. -/
theorem TimelockReads.changes (h : TimelockReads p m obj tx rows num i version lock sequence v)
    (keep : Changes rs m heap) (one : Clear rs obj 40) (two : Clear rs tx 56)
    (three : Clear rs (rows + word (104 * i) + 72#64) 4) (four : Clear rs num 8) :
    TimelockReads p heap obj tx rows num i version lock sequence v :=
  ⟨h.objRead, (keep.read (one.field 8 8 (by decide))).trans h.txAt,
    (keep.read (one.field 20 4 (by decide))).trans h.index, h.small, h.txRead,
    (keep.read (by simpa using two.field 0 8 (by decide))).trans h.rowsAt,
    keep.read (two.field 48 4 (by decide)) ▸ h.versionAt,
    keep.read (two.field 52 4 (by decide)) ▸ h.lockAt, h.rowRead, keep.read three ▸ h.sequenceAt,
    h.numRead, (keep.read four).trans h.number, h.pos, h.less⟩

/-- The number as a signed word. -/
theorem TimelockReads.signed (h : TimelockReads p m obj tx rows num i version lock sequence v) :
    (BitVec.ofInt 64 v).toInt = v := by
  have := h.pos
  have := h.less
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

/-- The code multiplies the index by 104 with three additions. -/
theorem timelock_row (rows : Word) (small : i < 2 ^ 15) :
    rows + (((BitVec.truncate 32 (word i)).zeroExtend 64 +
      ((BitVec.truncate 32 (word i)).zeroExtend 64 +
        (BitVec.truncate 32 (word i)).zeroExtend 64 <<< 1) <<< 2) <<< 3 + 72#64) =
      rows + word (104 * i) + 72#64 := by
  rw [Counts.low (by omega), BitVec.add_assoc]
  congr 2
  unfold word
  bv_omega

/-- A 32-bit number is not negative as a signed word. -/
theorem zeroExtend_signed (x : BitVec 32) : (x.zeroExtend 64 : Word).toInt = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

end BtcLean.Impl.ISA.X86.Interpreter
