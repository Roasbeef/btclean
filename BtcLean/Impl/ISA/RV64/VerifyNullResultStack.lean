import BtcLean.Impl.ISA.RV64.VerifyBackupResultStack
import BtcLean.Impl.ISA.RV64.VerifyNullResultFrame

/-!
  # Retaining both frames after the empty CHECKSIG result

  Checked claims:
  * Publishing a null result item retains both frames and any saved key.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp away)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {m : Memory} {s : State} {right : List UInt8} {flags : Flags}
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages

/-- The registers saved by both callers, the P2SH bit, the optional
backup and the guard survive publication of either result. -/
theorem NullReturnState.publish (caller : NullReturnState flags right s m)
    (kb : right.length ≤ 520) :
    NullReturnState flags right s (resultStack false m) := by
  have keep : KeyHash.PreservesCaller m (resultStack false m) := by
    exact KeyHash.falseStack_caller _
  apply caller.after kb
  · intro off lo hi
    apply keep <;> rw [BitVec.toNat_add, show (child sp).toNat = 0x7660 by decide] <;> omega
  · intro off lo hi
    apply keep <;> rw [BitVec.toNat_add, show sp.toNat = 0x7d30 by decide] <;> omega
  · exact keep _ (by decide) (by decide) (by decide)
  · exact resultStack_region _ _ (away (by decide)) (away (by decide)) (away (by decide))
      (away (by decide))
  · exact resultStack_region _ _ (away (by decide)) (away (by decide)) (away (by decide))
      (away (by decide))
  all_goals exact keep _ (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
