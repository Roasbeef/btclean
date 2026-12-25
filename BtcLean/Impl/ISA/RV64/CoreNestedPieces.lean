import BtcLean.Impl.ISA.RV64.CoreScriptHashPieces

/-!
  # The nested witness branch in the RV64 VerifyScript code

  If the redeem script is a witness program, VerifyScript runs a part of its
  code that no other spend reaches.

  Checked claims:
  * The part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open CoreEval (Linked)

set_option maxRecDepth 65536

private def nestedRaw := isa_region coreRV64VerifyScript 1654 472

/-- The branch from the return of IsWitnessProgram on. -/
def nestedCode := nestedRaw.val

/-- The linked address of the branch. -/
def nestedBase : Word := coreRV64VerifyScriptBase + 1654#64

variable {p : Permissions} {m : Memory}

/-- The branch is mapped and executable. -/
theorem linkedNested (h : Linked p m) :
    Mapped nestedBase nestedCode m ∧ TextAccess p nestedBase nestedCode.size := by
  have fits : 1654 + 472 ≤ coreRV64VerifyScript.size := by decide +kernel
  rw [show nestedCode = region coreRV64VerifyScript 1654 472 from nestedRaw.property]
  refine ⟨region_mapped (h .verify).1 _ _, ?_⟩
  rw [region_size fits]
  exact ⟨by decide, (h .verify).2.2.field 1654 472 fits⟩

/-- A jump into the branch goes on there. -/
theorem enterNested {pc : Word} {r : Nat → Word} {post : State → Prop} (j : Nat)
    (h : Linked p m) (at_ : pc = nestedBase + BitVec.ofNat 64 j)
    (next : Mapped nestedBase nestedCode m → TextAccess p nestedBase nestedCode.size →
      CheckedArrives p ⟨nestedBase + BitVec.ofNat 64 j, r, m⟩ post) :
    CheckedArrives p ⟨pc, r, m⟩ post :=
  at_ ▸ next (linkedNested h).1 (linkedNested h).2

end BtcLean.Impl.ISA.RV64.CoreScriptHash
