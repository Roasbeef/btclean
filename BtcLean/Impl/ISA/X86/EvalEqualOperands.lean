import BtcLean.Impl.ISA.X86.EvalEqualLocate

/-!
  # The two 20-byte x86-64 comparison operands

  The two operands come from end minus two slots and end minus
  one slot. The first is the computed digest and the second is
  the commitment. Lengths are derived from the vector ends.

  Checked claims:
  * Two length-twenty headers reach the nonempty comparison
    setup with the original pointers in RDI and RSI.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

private def loadPiece := isa_region coreAMD64EvalScript 17729 39

/-- The equality handler compares the top two vector lengths. -/
def loads := loadPiece.val

/-- Both reads and their length test are part of the linked body. -/
theorem loads_eq : loads = region coreAMD64EvalScript 17729 39 := loadPiece.property

/-- The checked comparison setup obtains both operand addresses and
their common length of 20 from the occupied headers. -/
theorem operands (mapped : Mapped base loads m)
    (ex : UserSpan p.executable base loads.size)
    (beginPtr : r 14 = array) (occupied : r 0 = 96)
    (slots : UserSpan p.readable array 96)
    (digest : Output.Header m (array + 48#64) left (left + 20) (left + 20))
    (commitment : Output.Header m (array + 72#64) right (right + 20) (right + 20))
    (target : (base + 375).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 375 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs dfSlot = r dfSlot ∧ t.regs 3 = r 3 ∧ t.regs 14 = array ∧
      t.regs 7 = left ∧ t.regs 6 = right ∧ t.regs 2 = 20) := by
  x86_block mapped
  simp only [beginPtr, occupied, zeroAdd, addZero, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot slots (by decide), Spend.xSlot slots (by decide),
    Spend.xSlot slots (by decide), Spend.xSlot slots (by decide), ?_⟩
  have x := digest.2.1
  have y := commitment.2.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at x y
  have width (a : Word) : a + 20 - a = 20 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [digest.1, commitment.1, x, y, width, width, ite_eq_left (by decide)]
  exact ⟨target, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, beginPtr, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
