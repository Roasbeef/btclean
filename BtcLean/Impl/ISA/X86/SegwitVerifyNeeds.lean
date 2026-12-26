import BtcLean.Impl.ISA.X86.EcdsaNeeds
import BtcLean.Impl.ISA.X86.SegwitTools

/-!
  # What verifySegwitV0 needs on x86-64

  This record collects the linked code of the method and what its two callees
  need.
-/

namespace BtcLean.Impl.ISA.X86.SegwitVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code and the callees with `depth` bytes of stack below the frame of the
method. The hash call takes at most `wireFee` in each library call, and the
ECDSA call at most `checkFee`. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth wireFee checkFee : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The method itself. -/
  code : Linked p I start (btcdAMD64VerifySegwitV0Base, btcdAMD64VerifySegwitV0)
  /-- The signature hash has enough stack. -/
  digest : ∃ d, 8 + (600 + d) ≤ depth ∧ SegwitHash.Tools p lib H d wireFee I start
  /-- The signature check has enough stack. -/
  check : ∃ d, 8 + (120 + d) ≤ depth ∧ Ecdsa.Needs p lib H d checkFee I start

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth wireFee checkFee : Nat}
  {I : Word → Prop} {start : Memory}

/-- The addresses are canonical. -/
theorem Needs.user (h : Needs p lib H depth wireFee checkFee I start) : Canonical p :=
  let ⟨_, _, needs⟩ := h.check
  needs.user

/-- A CALL has enough stack. -/
theorem Needs.deep (h : Needs p lib H depth wireFee checkFee I start) : 8 ≤ depth := by
  obtain ⟨d, le, _⟩ := h.check
  omega

end BtcLean.Impl.ISA.X86.SegwitVerify
