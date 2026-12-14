import BtcLean.Impl.ISA.X86.EvalEqualDispatch

/-!
  # The full x86-64 equality stack

  The linked equality code checks the occupied byte count before
  addressing either operand. A full four-slot array supplies 96
  bytes of headers and its final two slots contain the operands.

  Checked claims:
  * The non-underflow branch enters the comparison setup at +17729
    with both ends of the same stack and the live caller registers.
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

private def first := isa_region coreAMD64EvalScript 3342 64

/-- The region ends immediately after the checked subtraction of two
slots and the branch into the comparison setup. -/
def bounds := first.val

/-- The linked stack-depth test begins at the equality handler. -/
theorem bounds_eq : bounds = region coreAMD64EvalScript 3342 64 := first.property

/-- The size computation for a four-element stack takes the checked
non-underflow branch with both original array bounds in registers. -/
theorem locate (mapped : Mapped base bounds m)
    (ex : UserSpan p.executable base bounds.size)
    (bp : r 5 = sp + 1840) (access : UserSpan p.readable sp 1848)
    (obj : readLE m (sp + 160#64) 8 = stack)
    (read : UserSpan p.readable stack 24)
    (head : Output.Header m stack array (array + 96) (array + 96))
    (target : (base + 14387).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 14387 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs dfSlot = r dfSlot ∧
      t.regs 3 = array + 96 ∧ t.regs 14 = array ∧ t.regs 0 = 96) := by
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, obj, addZero]
  have slot : UserSpan p.readable stack 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot read (by decide), slot, ?_⟩
  have depth : array + 96 - array = 96 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [head.1, head.2.1, depth, ite_eq_right (by decide)]
  x86_block mapped
  exact ⟨target, _, .refl, rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
