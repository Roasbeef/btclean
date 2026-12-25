import BtcLean.Impl.ISA.X86.WitnessProgramPieces

/-!
  # The Taproot parts of the x86-64 VerifyWitnessProgram code

  These parts handle version 1 with a program of 32 bytes. The proofs run
  one part at a time, as they do for version 0.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Witness (Linked programEntry)

set_option maxRecDepth 65536

private def routeRaw := isa_region coreAMD64VerifyWitnessProgram 240 9
private def entryRaw := isa_region coreAMD64VerifyWitnessProgram 400 73
private def itemsRaw := isa_region coreAMD64VerifyWitnessProgram 1328 153
private def keyRaw := isa_region coreAMD64VerifyWitnessProgram 1481 109
private def singleRaw := isa_region coreAMD64VerifyWitnessProgram 1590 7
private def annexRaw := isa_region coreAMD64VerifyWitnessProgram 1926 174
private def sizeRaw := isa_region coreAMD64VerifyWitnessProgram 1402 79
private def commitRaw := isa_region coreAMD64VerifyWitnessProgram 1597 329
private def leafRaw := isa_region coreAMD64VerifyWitnessProgram 2105 72
private def acceptRaw := isa_region coreAMD64VerifyWitnessProgram 1568 22

/-- The test for version 1. -/
def routeCode := routeRaw.val

/-- The tests for the size, the wrapping and the flag. -/
def entryCode := entryRaw.val

/-- The tests for the number of items and the annex. -/
def itemsCode := itemsRaw.val

/-- The call of the signature check for the key path. -/
def keyCode := keyRaw.val

/-- The skip of the annex test for one item. -/
def singleCode := singleRaw.val

/-- The hash of the annex. -/
def annexCode := annexRaw.val

/-- The test for the size of the control block. -/
def sizeCode := sizeRaw.val

/-- The leaf hash and the check of the commitment. -/
def commitCode := commitRaw.val

/-- The choice by the leaf version. -/
def leafCode := leafRaw.val

/-- The success of a leaf with an unknown version. -/
def acceptCode := acceptRaw.val

/-- The Taproot parts of VerifyWitnessProgram. -/
inductive Piece where
  /-- The test for version 1. -/
  | route
  /-- The tests for the size, the wrapping and the flag. -/
  | entry
  /-- The tests for the number of items and the annex. -/
  | items
  /-- The call of the signature check for the key path. -/
  | key
  /-- The skip of the annex test for one item. -/
  | single
  /-- The hash of the annex. -/
  | annex
  /-- The test for the size of the control block. -/
  | size
  /-- The leaf hash and the check of the commitment. -/
  | commit
  /-- The choice by the leaf version. -/
  | leaf
  /-- The success of a leaf with an unknown version. -/
  | accept

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .route => 240
  | .entry => 400
  | .items => 1328
  | .key => 1481
  | .single => 1590
  | .annex => 1926
  | .size => 1402
  | .commit => 1597
  | .leaf => 2105
  | .accept => 1568

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := programEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .route => routeCode
  | .entry => entryCode
  | .items => itemsCode
  | .key => keyCode
  | .single => singleCode
  | .annex => annexCode
  | .size => sizeCode
  | .commit => commitCode
  | .leaf => leafCode
  | .accept => acceptCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreAMD64VerifyWitnessProgram.size ∧
      k.image = region coreAMD64VerifyWitnessProgram k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, routeRaw.property⟩
  · exact ⟨_, by decide +kernel, entryRaw.property⟩
  · exact ⟨_, by decide +kernel, itemsRaw.property⟩
  · exact ⟨_, by decide +kernel, keyRaw.property⟩
  · exact ⟨_, by decide +kernel, singleRaw.property⟩
  · exact ⟨_, by decide +kernel, annexRaw.property⟩
  · exact ⟨_, by decide +kernel, sizeRaw.property⟩
  · exact ⟨_, by decide +kernel, commitRaw.property⟩
  · exact ⟨_, by decide +kernel, leafRaw.property⟩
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

end BtcLean.Impl.ISA.X86.CoreTaproot
