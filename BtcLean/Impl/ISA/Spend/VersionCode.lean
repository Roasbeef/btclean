import BtcLean.Impl.Btcd.RiscV.Instruction
import BtcLean.Script.Interpreter.SigVersion

/-!
  # Core's numbers for the signature versions

  Checked claims:
  * `versionCode_old`: before tapscript the number is 0 for a legacy script
    and 1 for a witness script of version 0.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Script (SigVersion)

/-- The signature version in Core's encoding. -/
def versionCode : SigVersion → Word
  | .base => 0
  | .witnessV0 => 1
  | .tapscript => 3

/-- Before tapscript only two numbers are possible. -/
theorem versionCode_old {version : SigVersion} (old : version.isPreTapscript = true) :
    versionCode version = if version = .base then 0 else 1 := by
  cases version
  · rfl
  · rfl
  · cases old

end BtcLean.Impl.ISA.Spend
