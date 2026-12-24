import BtcLean.Impl.ISA.X86.EcdsaVerifies

/-!
  # What the signature check of btcd needs on x86-64

  This record collects the linked code of the two routines above the ECDSA
  verifier and the contract of the verifier.
-/

namespace BtcLean.Impl.ISA.X86.Ecdsa

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code and the verifier with `depth` bytes of stack below its return
address. One call takes at most `fee` from the heap. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The addresses are canonical. -/
  user : Canonical p
  /-- The code of CheckSignature. -/
  dispatch : Linked p I start (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature)
  /-- The code of VerifySigCheck. -/
  check : Linked p I start (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck)
  /-- The code of the verifier. -/
  verify : Linked p I start (btcdAMD64ECDSAVerifyBase, btcdAMD64ECDSAVerify)
  /-- The verifier returns the verdict. -/
  verifies : Verifies p lib H depth fee I start

end BtcLean.Impl.ISA.X86.Ecdsa
