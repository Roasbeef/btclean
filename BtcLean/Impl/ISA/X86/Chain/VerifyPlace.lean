import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The storage of btcd's verifyReorganizationValidity on x86-64

  The function gets two lists of block nodes and creates three arrays. The register RBP
  belongs to the caller, so the function saves it in its frame. It returns an error on the
  stack, in front of the space for its arguments.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The addresses, and the value of RBP at the entry. -/
structure VerifyPlace extends RV64.Chain.VerifyPlace where
  /-- The caller's value of RBP. -/
  base : Word

/-- The frame, the return address with the results and arguments on the stack, and the
arrays. -/
abbrev verifyFrame (sp : Word) (J : VerifyPlace) : List (Word × Nat) :=
  [(sp, 408), (sp + 408#64, 48), (J.one, 8 * J.vs.length), (J.two, 24 * J.vs.length),
    (J.three, 8 * J.ws.length)]

end BtcLean.Impl.ISA.X86.Chain
