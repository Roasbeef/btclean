import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.X86.EcdsaNeeds
import BtcLean.Impl.ISA.X86.LegacyNeeds
import BtcLean.Impl.ISA.X86.RemovalNeeds
import BtcLean.Impl.ISA.X86.SigCacheChecks

/-!
  # What baseSigVerifier.Verify needs on x86-64

  This record collects the linked code of the method and what its three
  callees need. The signature check is stated by its contract for the caches
  that `C` allows, so that one record covers an engine without a cache and one
  with a cache whose hits pass.
-/

namespace BtcLean.Impl.ISA.X86.BaseVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code and the callees with `depth` bytes of stack below the frame of the
method. The hash call takes at most `fee` from the heap, and the ECDSA call at
most `fee'` with a signature cache that `C` allows. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth fee fee' : Nat)
    (I : Word → Prop) (start : Memory) (C : Word → Prop) : Prop where
  /-- The addresses are canonical. -/
  user : Canonical p
  /-- The method itself. -/
  code : Linked p I start (btcdAMD64BaseSigVerifierVerifyBase, btcdAMD64BaseSigVerifierVerify)
  /-- The removal of the signature has enough stack. -/
  remove : ∃ d, 8 + (184 + d) ≤ depth ∧ Removal.Needs p lib H d I start
  /-- The signature hash has enough stack. -/
  digest : ∃ d, 8 + (240 + d) ≤ depth ∧ Legacy.Needs p lib H d fee I start
  /-- The code of CheckSignature. -/
  dispatch : Linked p I start (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature)
  /-- The signature check has enough stack. -/
  check : ∃ d, 8 + d ≤ depth ∧ SigCache.Checks p lib H d fee' I start C

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth fee fee' : Nat} {I : Word → Prop}
  {start : Memory} {C : Word → Prop}

/-- A CALL has enough stack. -/
theorem Needs.deep (h : Needs p lib H depth fee fee' I start C) : 8 ≤ depth := by
  obtain ⟨d, le, _⟩ := h.check
  omega

end BtcLean.Impl.ISA.X86.BaseVerify
