import BtcLean.Impl.ISA.Spend.StatusCode
import BtcLean.Script.Spend.SpendError

/-!
  # The status word of a failed spend

  VerifyScript reports script errors and its own errors through the same
  `ScriptError_t` pointer. The numbers are the positions in the enumeration
  of `script_error.h` in version 28.0.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- The number that Core writes for each error of a spend. -/
def spendCode : SpendError → BitVec 32
  | .script e => statusCode e
  | .evalFalse => 2
  | .sigPushOnly => 25
  | .cleanStack => 29
  | .discourageUpgradableWitnessProgram => 33
  | .discourageUpgradableTaprootVersion => 34
  | .discourageOpSuccess => 35
  | .witnessProgramWrongLength => 37
  | .witnessProgramWitnessEmpty => 38
  | .witnessProgramMismatch => 39
  | .witnessMalleated => 40
  | .witnessMalleatedP2sh => 41
  | .witnessUnexpected => 42
  | .schnorrSigSize => 44
  | .schnorrSigHashType => 45
  | .schnorrSig => 46
  | .taprootWrongControlSize => 47

end BtcLean.Impl.ISA.Spend
