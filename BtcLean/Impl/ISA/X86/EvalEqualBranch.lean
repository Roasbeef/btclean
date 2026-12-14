import BtcLean.Impl.ISA.X86.EvalEqualPublish

/-!
  # The x86-64 EQUALVERIFY result test

  The linked test of R13B chooses the popstack path on a match.
  The mismatch leg reloads the error slot and both empty
  alternate-stack bounds.

  Checked claims:
  * The checked test distinguishes the exact compared byte.
  * A mismatch writes status 11 and enters cleanup at +1344.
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

private def piece := isa_region coreAMD64EvalScript 18043 54

/-- The result test and the EQUALVERIFY failure store. -/
def decision := piece.val

/-- The result test and failure path are part of the linked image. -/
theorem decision_eq : decision = region coreAMD64EvalScript 18043 54 := piece.property

/-- The compared bit selects the popstack call or error path.
Registers and memory are unchanged at the branch target. -/
theorem branch (yes : Bool)
    (code : Mapped base decision m)
    (site : base = coreAMD64EvalScriptBase + 18043)
    (ex : UserSpan p.executable base decision.size)
    (bit : (r 13).truncate 8 = if yes then 1 else 0) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + (if yes then 12710 else 18052) ∧
      t.regs = r ∧ t.mem = m ∧ t.fsBase = fs := by
  x86_block code
  rw [bit]
  subst base
  cases yes
  · exact ⟨show (coreAMD64EvalScriptBase + 18052).toNat < 2 ^ 47 from by decide,
      _, .refl, rfl, rfl, rfl, rfl⟩
  exact ⟨show (coreAMD64EvalScriptBase + 12710).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl⟩

/-- The checked failure leg writes SCRIPT_ERR_EQUALVERIFY to the
actual nonnull status pointer and selects the false return. -/
theorem mismatch {err : Word}
    (code : Mapped base decision m)
    (site : base = coreAMD64EvalScriptBase + 18043)
    (ex : UserSpan p.executable base decision.size)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (read : UserSpan p.readable sp 1848)
    (status : readLE m (sp + 152#64) 8 = err)
    (alt : readLE m (sp + 320#64) 8 = 0 ∧ readLE m (sp + 328#64) 8 = 0)
    (nonzero : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨base + 9, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 1344 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 13 = 0 ∧
      t.regs 14 = 0 ∧ t.regs 15 = 0 ∧ t.mem = storeLE 4 m err 11 := by
  x86_block code
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [status, ite_eq_right (by simpa using nonzero)]
  x86_block code
  simp only [bp, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    status, alt.1, alt.2]
  iterate 3 refine ⟨Spend.xSlot read (by decide), ?_⟩
  refine ⟨write, ?_⟩
  have store := Eval.mapStore (v := 11) code ex write
  x86_block store
  subst base
  exact ⟨show (coreAMD64EvalScriptBase + 1344).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, top, bp, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
