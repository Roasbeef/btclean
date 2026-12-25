import BtcLean.Impl.ISA.X86.WitnessProgramPieces

/-!
  # The part of VerifyWitnessProgram for programs without a rule on x86-64

  A version above 0 jumps out of the prologue. These regions hold the tests
  that follow and the exits with success.

  Checked claims:
  * Each part is a slice of the linked function and stays mapped.
-/

namespace BtcLean.Impl.ISA.X86.Witness.Later

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

private def routeRaw := isa_region coreAMD64VerifyWitnessProgram 240 60
private def formRaw := isa_region coreAMD64VerifyWitnessProgram 400 73
private def acceptRaw := isa_region coreAMD64VerifyWitnessProgram 480 58

/-- The tests on the version, the P2SH argument and one flag. -/
def routeCode := routeRaw.val

/-- The test on the size of a version 1 program and the exit without the
TAPROOT flag. -/
def formCode := formRaw.val

/-- The call of IsPayToAnchor and the exits with success. -/
def acceptCode := acceptRaw.val

/-- The parts for programs without a rule. -/
inductive Piece where
  /-- The tests on the version, the P2SH argument and one flag. -/
  | route
  /-- The test on the size of a version 1 program. -/
  | form
  /-- The call of IsPayToAnchor and the exits with success. -/
  | accept

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .route => 240
  | .form => 400
  | .accept => 480

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := programEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .route => routeCode
  | .form => formCode
  | .accept => acceptCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreAMD64VerifyWitnessProgram.size ∧
      k.image = region coreAMD64VerifyWitnessProgram k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, routeRaw.property⟩
  · exact ⟨_, by decide +kernel, formRaw.property⟩
  · exact ⟨_, by decide +kernel, acceptRaw.property⟩

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem linkedPiece (h : Linked p m) (k : Piece) :
    Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .program).1 _ _, ?_⟩
  rw [region_size fits]
  exact (h .program).2.field k.offset n fits

/-- A jump into another part goes on there. -/
theorem enterPiece {pc fs : Word} {r : Nat → Word} {f : Flags} {post : State → Prop} (k : Piece)
    (j : Nat) (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → UserSpan p.executable k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, f, m, fs⟩ post) :
    CheckedArrives p ⟨pc, r, f, m, fs⟩ post :=
  at_ ▸ next (linkedPiece h k).1 (linkedPiece h k).2

end BtcLean.Impl.ISA.X86.Witness.Later
