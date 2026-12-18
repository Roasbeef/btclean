import SailExecuteKeyParseHelpers

/-!
  # The two checked encoding returns

  The engine still has clear flags. The same checked helper
  rule covers each actual encoding site with its own image.

  Checked claims:
  * The checked nil result and the paired return have the
    same caller and preserve the live signature slots.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live permissions separate writable outside)
open PushFixture (ram below)
open Execute (PolicySite)
open EngineWitness.KeyHash (policySP EncodingState CheckedPolicy)

set_option maxRecDepth 65536

variable {t u : State}

/-- The two callers use their original policy helpers under the
same live engine, with the actual link and checked flag read.
Sail retires both the body and the return instruction. -/
theorem checkHelper {base : Word} {bytes : Array (BitVec 8)} {method : UInt8}
    (held : EncodingState t u method)
    (site : PolicySite base bytes) (pc : u.pc = base)
    (code : NewEngine.Loaded live old u.mem base bytes
      (TextAccess permissions base bytes.size))
    (engine : u.regs 10 = EngineWitness.window 0)
    (even : u.regs 1 &&& ~~~1 = u.regs 1) :
    ∃ v, CheckedPolicy u v ∧ EncodingState t v method ∧
      PairedReturn ram base bytes u (· = v) := by
  obtain ⟨before, after, trace, decoded, step, back⟩ :=
    site.returns (p := withinText ram base bytes.size) (sp := policySP)
      pc code.1 (restricted code.2.1)
      (outside (by decide) (by decide) code.2.2.1 code.2.2.2)
      (writable (by decide) (by decide)) (by decide) held.stack
      (by rw [held.thread]; exact ⟨by decide, below (by decide)⟩)
      (by rw [held.thread, held.guard]; decide)
      (by rw [engine]; exact ⟨by decide, heapRead (by decide) (by decide)⟩)
      (by simpa [engine] using held.flags)
      (by rw [engine]; exact separate (by decide) (by decide) (by decide))
      even ⟨by decide, below (by decide)⟩
  obtain ⟨checked, paired⟩ := returnPair (t := after) (policyFetches site) code.2.1 code.1
    ⟨before, after, trace, decoded, step, rfl⟩
  have run : CheckedPolicy u after := ⟨checked, back⟩
  exact ⟨after, run, held.after run.2.2.1 run.2.2.2.1 run.frame, paired⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.checkHelper

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
