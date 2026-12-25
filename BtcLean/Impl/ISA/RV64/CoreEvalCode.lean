import BtcLean.Impl.Btcd.RiscV.Machine
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.CorePushOnlyImages
import BtcLean.Impl.ISA.CoreSha1Images
import BtcLean.Impl.ISA.CoreStackImages
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The code of the RV64 script interpreter

  EvalScript, VerifyScript and the functions that they call lie at fixed
  linked addresses. The functions of the signature check are listed
  separately. The RIPEMD-160 and SHA-1 functions follow a contract that asks
  for their code.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The linked functions of the interpreter. -/
inductive Code where
  /-- EvalScript. -/
  | eval
  /-- The growing insertion of the script stack. -/
  | copy
  /-- popstack. -/
  | pop
  /-- VerifyScript. -/
  | verify
  /-- CScript::IsPayToScriptHash. -/
  | scriptHash
  /-- CScript::IsWitnessProgram. -/
  | witness
  /-- CScript::IsPushOnly. -/
  | pushOnly
  /-- CScript::IsPushOnly from a position in the script. -/
  | pushOnlyFrom
  /-- CRIPEMD160::CRIPEMD160. -/
  | ripemdConstruct
  /-- CRIPEMD160::Write. -/
  | ripemdWrite
  /-- CRIPEMD160::Finalize. -/
  | ripemdFinalize
  /-- CSHA1::CSHA1. -/
  | sha1Construct
  /-- CSHA1::Write. -/
  | sha1Write
  /-- CSHA1::Finalize. -/
  | sha1Finalize
  /-- __cxa_guard_acquire. -/
  | guardAcquire

/-- The linked entry. -/
def Code.base : Code → Word
  | .eval => coreRV64EvalScriptBase
  | .copy => coreRV64StackCopyBase
  | .pop => coreRV64PopStackBase
  | .verify => coreRV64VerifyScriptBase
  | .scriptHash => coreRV64IsPayToScriptHashBase
  | .witness => coreRV64IsWitnessProgramBase
  | .pushOnly => coreRV64IsPushOnlyBase
  | .pushOnlyFrom => coreRV64IsPushOnlyFromBase
  | .ripemdConstruct => coreRV64Ripemd160CtorBase
  | .ripemdWrite => coreRV64Ripemd160WriteBase
  | .ripemdFinalize => coreRV64Ripemd160FinalizeBase
  | .sha1Construct => coreRV64Sha1CtorBase
  | .sha1Write => coreRV64Sha1WriteBase
  | .sha1Finalize => coreRV64Sha1FinalizeBase
  | .guardAcquire => coreRV64GuardAcquireBase

/-- The linked bytes. -/
def Code.image : Code → Array (BitVec 8)
  | .eval => coreRV64EvalScript
  | .copy => coreRV64StackCopy
  | .pop => coreRV64PopStack
  | .verify => coreRV64VerifyScript
  | .scriptHash => coreRV64IsPayToScriptHash
  | .witness => coreRV64IsWitnessProgram
  | .pushOnly => coreRV64IsPushOnly
  | .pushOnlyFrom => coreRV64IsPushOnlyFrom
  | .ripemdConstruct => coreRV64Ripemd160Ctor
  | .ripemdWrite => coreRV64Ripemd160Write
  | .ripemdFinalize => coreRV64Ripemd160Finalize
  | .sha1Construct => coreRV64Sha1Ctor
  | .sha1Write => coreRV64Sha1Write
  | .sha1Finalize => coreRV64Sha1Finalize
  | .guardAcquire => coreRV64GuardAcquire

end BtcLean.Impl.ISA.RV64.CoreEval
