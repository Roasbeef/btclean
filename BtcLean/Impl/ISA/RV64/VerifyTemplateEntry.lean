import BtcLean.Impl.ISA.RV64.VerifyFromPk
import BtcLean.Impl.ISA.RV64.VerifyEmpty

/-!
  # Constructing the RV64 template frame at verifier entry

  The template helpers reuse the last 96 bytes of the interpreter's
  frame. The verifier also uses three slots directly above that frame.

  Checked claims:
  * Every region outside both frames avoids the 120-byte workspace.
  * The two callee frames are aligned, readable and writable.
  * The verifier supplies the complete test and cleanup ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {m heap : Memory} {p : Permissions}
  {bias sp err fn a : Word} {n : Nat} {live : Word → Prop}

/-- The lowest temporary spill address of the two template calls. -/
def templateLow (sp : Word) : Word := sp + -96

/-- The verifier's stack begins at the end of the helper frames. -/
theorem templateTop (sp : Word) : sp = templateLow sp + 96 := by
  rw [templateLow, BitVec.add_assoc, show (-96 : Word) + 96 = 0#64 by decide, BitVec.add_zero]

private theorem helperBase (sp : Word) : child sp + 1648#64 = templateLow sp := by
  rw [child, BitVec.add_assoc]
  rfl

/-- An outside range avoids both the last 96 interpreter bytes and
the verifier's three adjacent slots. -/
theorem Outside.templates (h : Outside sp err a n) :
    DisjointRead (templateLow sp) 120 a n := by
  have first := h.2.1.storeField 1648 96 (by decide)
  rw [helperBase] at first
  intro i hi
  have lo := first i hi
  have upper := h.1 i hi
  rw [templateTop sp, ← BitVec.sub_sub, BitVec.toNat_sub] at upper
  change 720 ≤ (2 ^ 64 - 96 + (a + BitVec.ofNat 64 i - templateLow sp).toNat) % 2 ^ 64 at upper
  omega

/-- The two template frames inherit their permissions and alignment
from the two larger invocation frames. -/
theorem Frames.templates (h : Frames p sp) :
    (templateLow sp).toNat % 16 = 0 ∧ Span p.readable (templateLow sp) 96 ∧
    Span p.writable (templateLow sp) 96 := by
  have read := h.2.2.2.1.field 1648 96 (by decide)
  have write := h.2.2.2.2.field 1648 96 (by decide)
  rw [helperBase] at read write
  refine ⟨?_, read, write⟩
  have := h.2.2.1
  rw [templateLow, BitVec.toNat_add]
  change (sp.toNat + 18446744073709551520) % 2 ^ 64 % 16 = 0
  omega

/-- The checked caller prefix preserves the executable verifier range
through both template continuations. -/
theorem Loaded.templates (h : Loaded p m bias sp err fn) (keep : Preserved sp err m heap) :
    TemplateText p heap (templateLow sp) (bias + coreRV64VerifyScriptBase) verdictCode ∧
    DisjointRead sp 128 (bias + coreRV64VerifyScriptBase) verdictCode.size := by
  have fits : 0 + 1116 ≤ coreRV64VerifyScript.size := by decide +kernel
  have text := region_mapped (keep.mapped h.2.2.1 h.1) 0 1116
  have fetch := region_span h.2.1.2 fits
  have safe := h.2.2.1.field 0 1116 fits
  rw [BitVec.add_zero] at text fetch safe
  have apart : Outside sp err (bias + coreRV64VerifyScriptBase) verdictCode.size := by
    rw [verdictCode, region_size fits]
    exact safe
  exact ⟨⟨text, ⟨h.2.1.1, fetch⟩, apart.templates⟩,
    fun i hi => le_trans (by decide : 128 ≤ 720) (apart.1 i hi)⟩

/-- The test prefix includes all bytes needed by the destructor and
the original return. -/
theorem returnPrefix {base : Word} (text : TemplateText p m (templateLow sp) base verdictCode)
    (reserve : Span live base verdictCode.size) :
    Text.Mapped base part m ∧ TextAccess p base part.size ∧ Span live base part.size := by
  have fits : 0 + 612 ≤ verdictCode.size := by decide +kernel
  have eq : region verdictCode 0 612 = part := by
    simp only [verdictCode, part, region, List.toList_toArray, List.drop_zero, List.take_take]
    rfl
  have bytes := region_mapped text.1 0 612
  have fetch := region_span text.2.1.2 fits
  have regionLive := region_span reserve fits
  rw [eq, BitVec.add_zero] at bytes fetch regionLive
  exact ⟨bytes, ⟨text.2.1.1, fetch⟩, regionLive⟩

end BtcLean.Impl.ISA.RV64.Verify
