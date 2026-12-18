import SailExecuteKeyParseText
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierKey

/-!
  # The linked signature and key encoding helpers

  Both measured call sites use the engine flag word. Each
  actual method has its own image and return address.

  Checked claims:
  * Sail agrees with every supported fetch in either helper.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Execute (PolicySite)

set_option maxRecDepth 65536

/-- Both measured encoding helpers agree with Sail at every
supported instruction start in their respective images. -/
theorem policyFetches {base : Word} {bytes : Array (BitVec 8)} (site : PolicySite base bytes) :
    everyHalfword bytes 0 (bytes.size / 2) = true := by
  rcases site with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine halfword_join (code := btcdRV64CheckSignatureEncoding) (off := 0)
      (n := 256) (m := btcdRV64CheckSignatureEncoding.size / 2 - 256)
      (by decide +kernel) ?_
    decide +kernel
  decide +kernel

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.policyFetches

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
