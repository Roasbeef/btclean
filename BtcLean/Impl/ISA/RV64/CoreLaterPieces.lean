import BtcLean.Impl.ISA.RV64.CoreProgramPieces

/-!
  # The part of VerifyWitnessProgram for programs without a rule on RV64

  A version above 0 jumps out of the prologue. These regions hold the tests
  that follow and the exits with success.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness.Later

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

private def routeRaw := isa_region coreRV64VerifyWitnessProgram 228 34
private def formRaw := isa_region coreRV64VerifyWitnessProgram 374 40
private def anchorRaw := isa_region coreRV64VerifyWitnessProgram 636 18

/-- The tests on the version, the P2SH argument and one flag. -/
def routeCode := routeRaw.val

/-- The test on the size of a version 1 program and the exit without the
TAPROOT flag. -/
def formCode := formRaw.val

/-- The call of IsPayToAnchor. -/
def anchorCode := anchorRaw.val

/-- The parts for programs without a rule. -/
inductive Piece where
  /-- The tests on the version, the P2SH argument and one flag. -/
  | route
  /-- The test on the size of a version 1 program. -/
  | form
  /-- The call of IsPayToAnchor. -/
  | anchor

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .route => 228
  | .form => 374
  | .anchor => 636

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := programEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .route => routeCode
  | .form => formCode
  | .anchor => anchorCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreRV64VerifyWitnessProgram.size ∧
      k.image = region coreRV64VerifyWitnessProgram k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, routeRaw.property⟩
  · exact ⟨_, by decide +kernel, formRaw.property⟩
  · exact ⟨_, by decide +kernel, anchorRaw.property⟩

/-- Every part starts at an instruction address. -/
private theorem Piece.even (k : Piece) : k.base.toNat % 2 = 0 := by cases k <;> decide

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem linkedPiece (h : Linked p m) (k : Piece) :
    Mapped k.base k.image m ∧ TextAccess p k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .program).1 _ _, ?_⟩
  rw [region_size fits]
  exact ⟨k.even, (h .program).2.2.field k.offset n fits⟩

/-- A jump into another part goes on there. -/
theorem enterPiece {pc : Word} {r : Nat → Word} {post : State → Prop} (k : Piece) (j : Nat)
    (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → TextAccess p k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, m⟩ post) :
    CheckedArrives p ⟨pc, r, m⟩ post :=
  at_ ▸ next (linkedPiece h k).1 (linkedPiece h k).2

end BtcLean.Impl.ISA.RV64.CoreWitness.Later
