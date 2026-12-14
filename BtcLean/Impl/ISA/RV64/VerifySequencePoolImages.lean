import BtcLean.Impl.ISA.RV64.VerifyPairExampleMemory
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceRuntime

/-!
  # Linked executable images for RV64 Core sequence verification

  Only the interpreter, verifier, helper and service entry images
  required by the sequence entry are included. The data permissions
  of the pool are independent of this list.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

/-- Each constructor binds a linked entry to the corresponding code bytes. -/
inductive Images : Word → Array (BitVec 8) → Prop where
  | memset : Images coreRV64MemsetPLTBase coreRV64MemsetPLT
  | memmove : Images coreRV64MemmovePLTBase coreRV64MemmovePLT
  | copy : Images coreRV64StackCopyBase coreRV64StackCopy
  | eval : Images coreRV64EvalScriptBase coreRV64EvalScript
  | verify : Images coreRV64VerifyScriptBase coreRV64VerifyScript
  | hash : Images coreRV64IsPayToScriptHashBase coreRV64IsPayToScriptHash
  | reader : Images coreRV64GetOpBase coreRV64GetOp
  | witness : Images coreRV64IsWitnessProgramBase coreRV64IsWitnessProgram
  | delete : Images coreRV64SizedDeleteBase coreRV64SizedDelete
  | guard : Images coreRV64GuardAcquireBase coreRV64GuardAcquire
  | allocate : Images coreRV64OperatorNewBase coreRV64OperatorNew

end BtcLean.Impl.ISA.RV64.VerifySequencePool
