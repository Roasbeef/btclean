import BtcLean.Impl.ISA.RegionLiteral
import BtcLean.Impl.ISA.X86.WitnessCode

/-!
  # Parts of the x86-64 VerifyWitnessProgram code

  The proofs run one part of VerifyWitnessProgram at a time. Each part is a
  small literal that the kernel compares with the linked image.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

/-- The entry of VerifyWitnessProgram. -/
abbrev programEntry : Word := coreAMD64VerifyWitnessProgramBase

namespace Program

private def startRaw := isa_region coreAMD64VerifyWitnessProgram 0 237
private def leaveRaw := isa_region coreAMD64VerifyWitnessProgram 300 58
private def scriptRaw := isa_region coreAMD64VerifyWitnessProgram 368 31
private def countRaw := isa_region coreAMD64VerifyWitnessProgram 544 29
private def copyRaw := isa_region coreAMD64VerifyWitnessProgram 576 161
private def moveRaw := isa_region coreAMD64VerifyWitnessProgram 737 98
private def digestRaw := isa_region coreAMD64VerifyWitnessProgram 835 187
private def inlineRaw := isa_region coreAMD64VerifyWitnessProgram 1024 12
private def mismatchRaw := isa_region coreAMD64VerifyWitnessProgram 1040 35
private def keyRaw := isa_region coreAMD64VerifyWitnessProgram 1080 240

/-- The prologue and the choice by the size of the program. -/
def startCode := startRaw.val

/-- The release of the script and the epilogue. -/
def leaveCode := leaveRaw.val

/-- The test for an empty witness and the failure exit. -/
def scriptCode := scriptRaw.val

/-- The test for two witness items. -/
def countCode := countRaw.val

/-- The copy of the last witness item. -/
def copyCode := copyRaw.val

/-- The move of the copy into the script object. -/
def moveCode := moveRaw.val

/-- The hash of the script, its comparison and the call that follows. -/
def digestCode := digestRaw.val

/-- The copy of a short script. -/
def inlineCode := inlineRaw.val

/-- The exit for a wrong hash. -/
def mismatchCode := mismatchRaw.val

/-- The script for a key hash and its execution. -/
def keyCode := keyRaw.val

/-- The parts of VerifyWitnessProgram that these spends can reach. -/
inductive Piece where
  /-- The prologue and the choice by the size of the program. -/
  | start
  /-- The release of the script and the epilogue. -/
  | leave
  /-- The test for an empty witness and the failure exit. -/
  | script
  /-- The test for two witness items. -/
  | count
  /-- The copy of the last witness item. -/
  | copy
  /-- The move of the copy into the script object. -/
  | move
  /-- The hash of the script, its comparison and the call that follows. -/
  | digest
  /-- The copy of a short script. -/
  | inline
  /-- The exit for a wrong hash. -/
  | mismatch
  /-- The script for a key hash and its execution. -/
  | key

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .start => 0
  | .leave => 300
  | .script => 368
  | .count => 544
  | .copy => 576
  | .move => 737
  | .digest => 835
  | .inline => 1024
  | .mismatch => 1040
  | .key => 1080

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := programEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .start => startCode
  | .leave => leaveCode
  | .script => scriptCode
  | .count => countCode
  | .copy => copyCode
  | .move => moveCode
  | .digest => digestCode
  | .inline => inlineCode
  | .mismatch => mismatchCode
  | .key => keyCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreAMD64VerifyWitnessProgram.size ∧
      k.image = region coreAMD64VerifyWitnessProgram k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, startRaw.property⟩
  · exact ⟨_, by decide +kernel, leaveRaw.property⟩
  · exact ⟨_, by decide +kernel, scriptRaw.property⟩
  · exact ⟨_, by decide +kernel, countRaw.property⟩
  · exact ⟨_, by decide +kernel, copyRaw.property⟩
  · exact ⟨_, by decide +kernel, moveRaw.property⟩
  · exact ⟨_, by decide +kernel, digestRaw.property⟩
  · exact ⟨_, by decide +kernel, inlineRaw.property⟩
  · exact ⟨_, by decide +kernel, mismatchRaw.property⟩
  · exact ⟨_, by decide +kernel, keyRaw.property⟩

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

end Program

end BtcLean.Impl.ISA.X86.Witness
