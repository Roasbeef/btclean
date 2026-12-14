import BtcLean.Impl.ISA.X86.EvalEqualBranch
import BtcLean.Impl.ISA.CoreStackImages

/-!
  # Calling popstack for the successful EQUALVERIFY

  The checked matching path reloads the main vector from the locking
  interpreter frame. Its call target is the separately pinned helper.

  Checked claims:
  * `popCall` passes the same stack object and saves the +12725 link.
  * `popResume` reads the alternate bounds and reaches the depth check.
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

private def piece := isa_region coreAMD64EvalScript 12710 37

/-- The call and rejoin instructions of the matching arm. -/
def matchCode := piece.val

/-- The matching arm is the linked slice starting at +12710. -/
theorem match_eq : matchCode = region coreAMD64EvalScript 12710 37 := piece.property

/-- The linked CALL saves its actual return address and supplies the
main vector as the first argument and in the callee-saved RBX. -/
theorem popCall (code : Mapped base matchCode m)
    (site : base = coreAMD64EvalScriptBase + 12710)
    (ex : UserSpan p.executable base matchCode.size)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (read : UserSpan p.readable sp 1848) (save : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64PopStackBase ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧ t.regs 3 = stack ∧ t.regs 7 = stack ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64EvalScriptBase + 12725) := by
  x86_block code
  simp only [bp, top, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  subst base
  exact ⟨Spend.xSlot read (by decide), save, show coreAMD64PopStackBase.toNat < 2 ^ 47 from
    by decide, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl⟩

/-- After the helper's tail call returns, the matching arm reads the empty
alternate vector and resumes the stack-depth check with RAX set to RBX. -/
theorem popResume (code : Mapped base matchCode m)
    (site : base = coreAMD64EvalScriptBase + 12710)
    (ex : UserSpan p.executable base matchCode.size)
    (bp : r 5 = sp + 1840) (read : UserSpan p.readable sp 1848)
    (alt : readLE m (sp + 320#64) 8 = 0 ∧ readLE m (sp + 328#64) 8 = 0) :
    CheckedArrives p ⟨base + 15, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 659 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.regs 0 = r 3 ∧ t.regs 13 = 0 ∧ t.regs 15 = 0 := by
  x86_block code
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, alt.1, alt.2]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  subst base
  exact ⟨show (coreAMD64EvalScriptBase + 659).toNat < 2 ^ 47 from
    by decide, _, .refl, rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
