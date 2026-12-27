import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreTimelock
import BtcLean.Impl.ISA.StackBlock

/-!
  # What Core's two timelock functions read on RV64

  CheckLockTime and CheckSequence get the checker and a CScriptNum. They
  read the version, the lock time and the sequence of one input. They change
  only their own stack.

  Checked claims:
  * Stores outside these places keep all values.
  * The fields that the functions load are aligned.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)

/-- The checker at `obj`, its transaction at `tx`, the record of the input
`i` in the table at `rows` and the number at `num`. -/
structure TimelockReads (p : Permissions) (m : Memory) (obj tx rows num : Word) (i : Nat)
    (version lock sequence : BitVec 32) (v : Int) : Prop where
  /-- The checker can be read. -/
  objRead : Span p.readable obj 40
  /-- It is aligned. -/
  objEven : obj.toNat % 8 = 0
  /-- Its transaction. -/
  txAt : readLE m (obj + 8#64) 8 = tx
  /-- Its input index. -/
  index : readLE m (obj + 20#64) 4 = word i
  /-- The index is small. -/
  small : i < 2 ^ 15
  /-- The transaction can be read. -/
  txRead : Span p.readable tx 56
  /-- It is aligned. -/
  txEven : tx.toNat % 8 = 0
  /-- The table of the inputs. -/
  rowsAt : readLE m tx 8 = rows
  /-- The version. -/
  versionAt : (readLE m (tx + 48#64) 4).truncate 32 = version
  /-- The lock time. -/
  lockAt : (readLE m (tx + 52#64) 4).truncate 32 = lock
  /-- The sequence can be read. -/
  rowRead : DataAccess p.readable (rows + word (104 * i) + 72#64) 4
  /-- The sequence. -/
  sequenceAt : (readLE m (rows + word (104 * i) + 72#64) 4).truncate 32 = sequence
  /-- The number can be read. -/
  numRead : DataAccess p.readable num 8
  /-- The number. -/
  number : readLE m num 8 = BitVec.ofInt 64 v
  /-- It is not negative. -/
  pos : 0 ≤ v
  /-- It is small. -/
  less : v < 2 ^ 63

/-- The stack slots of the two functions. -/
def timelockSlots : List (Word × Nat) := [(18446744073709551584#64, 32)]

/-- A timelock function has returned `bit` to `back`. -/
def TimelockDone (sp back : Word) (r : Nat → Word) (m : Memory) (bit : Bool) (t : State) : Prop :=
  t.pc = back ∧ (∀ j ∈ 2 :: saved, t.regs j = r j) ∧ Changes (spots sp timelockSlots) m t.mem ∧
    t.regs 10 = if bit then 1#64 else 0#64

variable {p : Permissions} {m heap : Memory} {obj tx rows num : Word} {i : Nat}
  {version lock sequence : BitVec 32} {v : Int} {rs : List (Word × Nat)}

/-- Stores elsewhere change none of these values. -/
theorem TimelockReads.changes (h : TimelockReads p m obj tx rows num i version lock sequence v)
    (keep : Changes rs m heap) (one : Clear rs obj 40) (two : Clear rs tx 56)
    (three : Clear rs (rows + word (104 * i) + 72#64) 4) (four : Clear rs num 8) :
    TimelockReads p heap obj tx rows num i version lock sequence v :=
  ⟨h.objRead, h.objEven, (keep.read (one.field 8 8 (by decide))).trans h.txAt,
    (keep.read (one.field 20 4 (by decide))).trans h.index, h.small, h.txRead, h.txEven,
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

/-- The code multiplies the index by the size of a record. -/
theorem timelock_row (rows : Word) (i : Nat) :
    rows + (word i * 104#64 + 72#64) = rows + word (104 * i) + 72#64 := by
  rw [BitVec.add_assoc, show word (104 * i) = word i * 104#64 from by
    rw [Nat.mul_comm]
    exact BitVec.ofNat_mul ..]

end BtcLean.Impl.ISA.RV64.CoreEval
