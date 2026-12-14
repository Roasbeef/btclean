import SailVerifySequence
import BtcLean.Impl.ISA.Spend.SplitFour

/-!
  # RV64 Core text for the two-script caller

  The nonempty unlocking script replaces data in the caller's first
  prevector region. None of the eleven certified images overlaps it.

  Checked claims:
  * Installing the unlocking script preserves permission, mapping and
    checked Sail decoding on every authorized executable image.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreSplit

open VerifySequencePool (Images permissions)
open VerifySplitFixture (memory)

set_option maxRecDepth 65536

/-- Installing the unlocking bytes leaves the same eleven certified
executable images at their original addresses. -/
theorem initial {sig pk : List UInt8} (small : pk.length ≤ 10000) :
    Loaded permissions Images (memory sig pk) := by
  intro a code image
  obtain ⟨ex, mapped, checked⟩ := CoreSequence.initial small a code image
  have frame := Core.SplitScript.frame (VerifySequenceFixture.memory pk) sig
  refine ⟨ex, frame.mapped (Core.SplitScript.apart ?_) mapped, checked⟩
  cases image <;> decide +kernel

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSplit.initial

end BtcLean.Impl.ISA.RV64.SailCheck.CoreSplit
