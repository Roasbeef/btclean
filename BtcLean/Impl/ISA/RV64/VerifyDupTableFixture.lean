import BtcLean.Impl.ISA.RV64.VerifyDupTable
import BtcLean.Impl.ISA.RV64.VerifySplitFixtureMemory

/-!
  # The OP_DUP dispatch table in the RV64 Core caller

  The existing external-script layout already contains the linked
  table. Installing scriptSig leaves that interval untouched.

  Checked claims:
  * The complete image is mapped at the linked dispatch address.
  * The OP_DUP lookup is aligned, readable and protected through
    the unlocking interpreter.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open EngineWitness (Segment)
open VerifyWitness (sp low away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex regs live kept outside access)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After installing the unlocking script, the OP_DUP caller still
has the exact linked table and all permissions for its lookup. -/
theorem dupTable {sig : List UInt8} :
    Verify.DupTable permissions live (memory sig [118]) 0 sp low (regs 15) := by
  have installed : Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch
      (VerifySequenceFixture.memory [118]) :=
    Segment.mappedWith (i := imageIndex coreRV64EvalDispatchBase)
      (VerifySequenceFixture.ordered (bytes := [118]) (by decide)) rfl
  exact ⟨(Core.SplitScript.frame _ sig).mapped (Core.SplitScript.apart (by decide +kernel))
    installed, ⟨kept (by decide +kernel), away (by decide +kernel),
      outside (by decide +kernel)⟩, access (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture
