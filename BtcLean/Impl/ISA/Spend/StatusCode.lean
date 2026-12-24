import BtcLean.Script.Interpreter.ScriptError

/-!
  # The status word of a failed script

  Core reports why a script failed through a `ScriptError_t` pointer. The
  numbers are the positions in the enumeration of `script_error.h` in
  version 28.0.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- The number that Core writes for each script error. An invalid number is
an exception that Core reports as an unknown error. -/
def statusCode : ScriptError → BitVec 32
  | .invalidNumber => 1
  | .opReturn => 3
  | .scriptSize => 4
  | .pushSize => 5
  | .opCount => 6
  | .stackSize => 7
  | .sigCount => 8
  | .pubkeyCount => 9
  | .verify => 10
  | .equalVerify => 11
  | .checkMultiSigVerify => 12
  | .checkSigVerify => 13
  | .numEqualVerify => 14
  | .badOpcode => 15
  | .disabledOpcode => 16
  | .invalidStackOperation => 17
  | .invalidAltstackOperation => 18
  | .unbalancedConditional => 19
  | .negativeLockTime => 20
  | .unsatisfiedLockTime => 21
  | .sigHashType => 22
  | .sigDer => 23
  | .minimalData => 24
  | .sigHighS => 26
  | .sigNullDummy => 27
  | .pubkeyType => 28
  | .minimalIf => 30
  | .sigNullFail => 31
  | .discourageUpgradableNops => 32
  | .discourageUpgradablePubkeyType => 36
  | .witnessPubkeyType => 43
  | .schnorrSigSize => 44
  | .schnorrSigHashType => 45
  | .schnorrSig => 46
  | .tapscriptValidationWeight => 48
  | .tapscriptCheckMultiSig => 49
  | .tapscriptMinimalIf => 50
  | .opCodeSeparator => 51
  | .sigFindAndDelete => 52

end BtcLean.Impl.ISA.Spend
