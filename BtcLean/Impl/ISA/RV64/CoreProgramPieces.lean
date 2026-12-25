import BtcLean.Impl.ISA.RV64.CoreWitnessCode
import BtcLean.Impl.ISA.RegionLiteral

/-!
  # Parts of the RV64 VerifyWitnessProgram code

  The proofs run one part of VerifyWitnessProgram at a time. Each part is a
  small literal that the kernel compares with the linked image.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

/-- The entry of VerifyWitnessProgram. -/
abbrev programEntry : Word := coreRV64VerifyWitnessProgramBase

namespace Program

private def startRaw := isa_region coreRV64VerifyWitnessProgram 0 228
private def leaveRaw := isa_region coreRV64VerifyWitnessProgram 262 92
private def emptyRaw := isa_region coreRV64VerifyWitnessProgram 354 20
private def copyRaw := isa_region coreRV64VerifyWitnessProgram 418 218
private def keyRaw := isa_region coreRV64VerifyWitnessProgram 654 216

/-- The prologue and the choice by the size of the program. -/
def startCode := startRaw.val

/-- The release of the script and the epilogue. -/
def leaveCode := leaveRaw.val

/-- The test for an empty witness. -/
def emptyCode := emptyRaw.val

/-- The copy of the witness script, its hash and the comparison. -/
def copyCode := copyRaw.val

/-- The script for a key hash and both calls of ExecuteWitnessScript. -/
def keyCode := keyRaw.val

/-- The parts of VerifyWitnessProgram that version 0 can reach. -/
inductive Piece where
  /-- The prologue and the choice by the size of the program. -/
  | start
  /-- The release of the script and the epilogue. -/
  | leave
  /-- The test for an empty witness. -/
  | empty
  /-- The copy of the witness script, its hash and the comparison. -/
  | copy
  /-- The script for a key hash and both calls of ExecuteWitnessScript. -/
  | key

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .start => 0
  | .leave => 262
  | .empty => 354
  | .copy => 418
  | .key => 654

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := programEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .start => startCode
  | .leave => leaveCode
  | .empty => emptyCode
  | .copy => copyCode
  | .key => keyCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreRV64VerifyWitnessProgram.size ∧
      k.image = region coreRV64VerifyWitnessProgram k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, startRaw.property⟩
  · exact ⟨_, by decide +kernel, leaveRaw.property⟩
  · exact ⟨_, by decide +kernel, emptyRaw.property⟩
  · exact ⟨_, by decide +kernel, copyRaw.property⟩
  · exact ⟨_, by decide +kernel, keyRaw.property⟩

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

end Program

end BtcLean.Impl.ISA.RV64.CoreWitness
