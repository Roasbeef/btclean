import BtcLean.Impl.ISA.X86.BaseVerifyNeeds
import BtcLean.Impl.ISA.X86.GoClassifies
import BtcLean.Impl.ISA.X86.GoTarget
import BtcLean.Impl.ISA.X86.VerifierNeeds

/-!
  # What btcd's CHECKSIG opcode needs on x86-64

  This record collects the linked code of the opcode, what the verifier
  constructor and the verify method need, and the runtime calls that classify
  an error.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code and the callees with `depth` bytes of stack below the frame of the
opcode. One parse call takes at most `fee` from the heap, the double hash at
most `hashFee`, the ECDSA call at most `checkFee` and errors.As at most
`askFee`, with a signature cache that `C` allows. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap)
    (depth fee hashFee checkFee askFee : Nat) (I : Word → Prop) (start : Memory)
    (C : Word → Prop := (· = 0)) : Prop where
  /-- The opcode itself. -/
  code : Linked p I start (btcdAMD64OpcodeCheckSigBase, btcdAMD64OpcodeCheckSig)
  /-- The verifier constructor has enough stack. -/
  build : ∃ d, 8 + (560 + d) ≤ depth ∧ SigParse.Builds p lib H d fee I start
  /-- The method that selects a verifier. -/
  dispatch : Linked p I start (btcdAMD64SigVerifierVerifyBase, btcdAMD64SigVerifierVerify)
  /-- The verify method has enough stack. -/
  verify : ∃ d, 8 + (192 + d) ≤ depth ∧ BaseVerify.Needs p lib H d hashFee checkFee I start C
  /-- The allocation of an object. -/
  make : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject)
  /-- The descriptor of a script error. -/
  type : Constant p I start (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType)
  /-- The runtime allocates a script error. -/
  targets : ∃ d, 8 + d ≤ depth ∧ Targets p lib H d
  /-- The code of errors.As. -/
  ask : Linked p I start (btcdAMD64ErrorsAsBase, btcdAMD64ErrorsAs)
  /-- The descriptor of a pointer to a script error. -/
  pointer : Constant p I start
    (btcdAMD64ScriptErrorPointerTypeBase, btcdAMD64ScriptErrorPointerType)
  /-- The function errors.As. -/
  classifies : ∃ d, 8 + d ≤ depth ∧ Classifies p lib H d askFee I start

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {depth fee hashFee checkFee askFee : Nat} {I : Word → Prop} {start : Memory} {C : Word → Prop}

/-- The addresses are canonical. -/
theorem Needs.user (h : Needs p lib H depth fee hashFee checkFee askFee I start C) :
    Canonical p :=
  let ⟨_, _, needs⟩ := h.build
  needs.parser.user

/-- A CALL has enough stack. -/
theorem Needs.deep (h : Needs p lib H depth fee hashFee checkFee askFee I start C) :
    8 ≤ depth := by
  obtain ⟨d, le, _⟩ := h.build
  omega

end BtcLean.Impl.ISA.X86.OpCheckSig
