import BtcLean.Impl.Btcd.RiscV.Machine
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.CorePushOnlyImages
import BtcLean.Impl.ISA.CoreStackImages
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The code of the x86-64 script interpreter

  EvalScript, VerifyScript and the functions that they call lie at fixed
  linked addresses. The functions of the signature check are listed
  separately. The RIPEMD-160 functions follow a contract that asks for
  their code.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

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

/-- The linked entry. -/
def Code.base : Code → Word
  | .eval => coreAMD64EvalScriptBase
  | .copy => coreAMD64StackCopyBase
  | .pop => coreAMD64PopStackBase
  | .verify => coreAMD64VerifyScriptBase
  | .scriptHash => coreAMD64IsPayToScriptHashBase
  | .witness => coreAMD64IsWitnessProgramBase
  | .pushOnly => coreAMD64IsPushOnlyBase
  | .pushOnlyFrom => coreAMD64IsPushOnlyFromBase
  | .ripemdConstruct => coreAMD64Ripemd160CtorBase
  | .ripemdWrite => coreAMD64Ripemd160WriteBase
  | .ripemdFinalize => coreAMD64Ripemd160FinalizeBase

/-- The linked bytes. -/
def Code.image : Code → Array (BitVec 8)
  | .eval => coreAMD64EvalScript
  | .copy => coreAMD64StackCopy
  | .pop => coreAMD64PopStack
  | .verify => coreAMD64VerifyScript
  | .scriptHash => coreAMD64IsPayToScriptHash
  | .witness => coreAMD64IsWitnessProgram
  | .pushOnly => coreAMD64IsPushOnly
  | .pushOnlyFrom => coreAMD64IsPushOnlyFrom
  | .ripemdConstruct => coreAMD64Ripemd160Ctor
  | .ripemdWrite => coreAMD64Ripemd160Write
  | .ripemdFinalize => coreAMD64Ripemd160Finalize

end BtcLean.Impl.ISA.X86.Interpreter
