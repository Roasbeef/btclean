import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.X86.EcdsaNeeds
import BtcLean.Impl.ISA.X86.LegacyNeeds
import BtcLean.Impl.ISA.X86.RemovalNeeds

/-!
  # What baseSigVerifier.Verify needs on x86-64

  This record collects the linked code of the method and what its three
  callees need.
-/

namespace BtcLean.Impl.ISA.X86.BaseVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code and the callees with `depth` bytes of stack below the frame of the
method. The hash call takes at most `fee` from the heap, and the ECDSA call at
most `fee'`. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth fee fee' : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The method itself. -/
  code : Linked p I start (btcdAMD64BaseSigVerifierVerifyBase, btcdAMD64BaseSigVerifierVerify)
  /-- The removal of the signature has enough stack. -/
  remove : ∃ d, 8 + (184 + d) ≤ depth ∧ Removal.Needs p lib H d I start
  /-- The signature hash has enough stack. -/
  digest : ∃ d, 8 + (240 + d) ≤ depth ∧ Legacy.Needs p lib H d fee I start
  /-- The signature check has enough stack. -/
  check : ∃ d, 8 + (120 + d) ≤ depth ∧ Ecdsa.Needs p lib H d fee' I start

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth fee fee' : Nat} {I : Word → Prop}
  {start : Memory}

/-- The addresses are canonical. -/
theorem Needs.user (h : Needs p lib H depth fee fee' I start) : Canonical p :=
  let ⟨_, _, needs⟩ := h.check
  needs.user

/-- A CALL has enough stack. -/
theorem Needs.deep (h : Needs p lib H depth fee fee' I start) : 8 ≤ depth := by
  obtain ⟨d, le, _⟩ := h.check
  omega

end BtcLean.Impl.ISA.X86.BaseVerify
