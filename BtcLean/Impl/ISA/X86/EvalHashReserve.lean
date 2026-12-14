import BtcLean.Impl.ISA.X86.EvalHashPop
import BtcLean.Impl.ISA.X86.StackCopyData

/-!
  # The x86-64 allocation for the HASH160 stack item

  The just-popped header leaves room in the existing array. The
  interpreter computes the result width from its local vector and
  clears the retired slot before requesting the new allocation.

  Checked claims:
  * The common stack branch asks for exactly 20 bytes at +2969.
  * Only the retired header and pushed return link change.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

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


private def allocationPart := isa_region coreAMD64EvalScript 2899 70

/-- The block runs from the sized-delete return to the operator new call. -/
def allocateCode := allocationPart.val

/-- These 70 bytes belong to the linked HASH160 continuation. -/
theorem allocateCode_eq : allocateCode = region coreAMD64EvalScript 2899 70 :=
  allocationPart.property

/-- The checked handler takes the spare-capacity branch. The
nonnegative length comes from the live digest vector's bounds. -/
theorem reserve {array buf : Word}
    (mapped : Mapped base allocateCode m) (exec : UserSpan p.executable base allocateCode.size)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (main : r 14 = stack)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array (array + 48#64) (array + 96#64))
    (digest : Output.Header m (sp + 960#64) buf (buf + 20#64) (buf + 20#64))
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (write : UserSpan p.writable (array + 48#64) 24)
    (save : UserSpan p.writable (sp - 8) 8)
    (user : (base + 2970989).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 2970989 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 3 = array + 48#64 ∧ t.regs 7 = 20 ∧ t.regs 13 = 20 ∧
      t.regs 48 = r 48 ∧ t.mem = storeLE 8
        (StackCopy.cleared m (array + 48#64)) (sp - 8) (base + 70)) := by
  x86_block mapped
  simp only [bp, main, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  refine ⟨read.field 8 8 (by decide), Spend.xSlot frame (by decide),
    read.field 16 8 (by decide), ?_⟩
  rw [head.2.1, head.2.2, ite_eq_right (by simp)]
  x86_block mapped
  have distance : buf + 20#64 - buf = 20#64 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have finish := digest.2.1
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at finish ⊢
  rw [finish, digest.1, distance]
  have hi := write.field 16 8 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hi
  have lo : UserSpan p.writable (array + 48#64) 8 := by simpa using write.field 0 8 (by decide)
  have mid := write.field 8 8 (by decide)
  rw [BitVec.add_assoc] at mid
  refine ⟨Spend.xSlot frame (by decide), Spend.xSlot frame (by decide), hi, ?_⟩
  have a := Eval.mapStore (v := 0) mapped exec hi
  x86_block a
  simp only [zeroAdd, addZero]
  refine ⟨by simpa using write.field 0 16 (by decide), ?_⟩
  have b := Eval.mapStore (v := 0) a exec lo
  have c := Eval.mapStore (v := 0) b exec mid
  x86_block c
  rw [ite_eq_right (by simp)]
  x86_block c
  rw [distance, ite_eq_right (by decide)]
  x86_block c
  simp only [top]
  exact ⟨save, user, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl,
    by simp [StackCopy.cleared, BitVec.add_assoc]⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
