import BtcLean.Impl.ISA.X86.EvalEqualPopDigest
import BtcLean.Impl.ISA.CoreStackImages

/-!
  # Core's choice of the initialized Boolean vector

  With two occupied entries and four available, selection always
  stays in the spare-capacity arm. The conditional move uses the low
  byte preserved by both sized deletes.

  Checked claims:
  * The actual RIP-relative addresses are the linked Boolean objects.
  * The branch keeps the first free slot and selects the correct object.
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

private def selector := isa_region coreAMD64EvalScript 17868 42

/-- The linked selector ends at the conditional branch on capacity. -/
def selectCode := selector.val

/-- The selector begins at the second sized delete's return address. -/
theorem select_eq : selectCode = region coreAMD64EvalScript 17868 42 := selector.property

/-- The source vector is Core's initialized true or false object. -/
def boolVector (yes : Bool) : Word :=
  if yes then coreAMD64TrueVector else coreAMD64FalseVector

/-- The caller selects the correct static vector with CMOVE, keeps
the Boolean byte, and takes the branch with two spare entries. -/
theorem selectVector (yes : Bool) (mapped : Mapped base selectCode m)
    (site : base = coreAMD64EvalScriptBase + 17868)
    (ex : UserSpan p.executable base selectCode.size)
    (bp : r 5 = sp + 1840) (saved : r 14 = stack)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array (array + 48#64) (array + 96#64))
    (bit : (r 13).truncate 8 = if yes then 1 else 0)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 17910 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 3 = array + 48 ∧ t.regs 14 = boolVector yes := by
  x86_block mapped
  subst base
  cases yes <;>
    simp (config := { decide := true }) only [saved, bit, ite_false,
      ite_true, BitVec.reduceSignExtend, put_apply, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg,
      BitVec.reduceAdd, arg]
  all_goals
    erw [head.2.1, head.2.2]
    rw [ite_eq_right (by simp)]
    refine ⟨read.field 8 8 (by decide), trivial, trivial, Spend.xSlot frame (by decide),
      read.field 16 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl⟩
    exact (show (coreAMD64EvalScriptBase + 17910).toNat < 2 ^ 47 from by decide)

end BtcLean.Impl.ISA.X86.Eval.Equal
