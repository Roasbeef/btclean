import BtcLean.Impl.ISA.X86.EvalLegacyInputCheck

/-!
  # Choosing the script for an input

  The loop compares its moving index with the saved signing index.
  Only their low words participate in the comparison.

  Checked claims:
  * The equality arm enters the script reader. The unequal arm
    enters the empty script writer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The saved input number and R14 select the copied script exactly
when their four-byte values agree. Neither arm changes memory. -/
theorem scriptChoice (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (read : UserSpan p.readable (sp + 24) 4) :
    CheckedArrives p ⟨base + 709, r, f, m, fs⟩ (fun t =>
      t.pc = (if (readLE m (sp + 24) 4).truncate 32 = (r 14).truncate 32 then
        base + 397 else base + 720) ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨read, ?_⟩
  have narrow (a b : BitVec 32) : (a.zeroExtend 64 == b.zeroExtend 64) = true ↔ a = b := by
    rw [beq_iff_eq]
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have same := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at same
    apply BitVec.eq_of_toNat_eq
    omega
  simp only [narrow]
  split_ifs
  · exact ⟨(ex.2 397 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 720 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
