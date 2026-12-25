import BtcLean.Impl.ISA.RV64.CoreProgramPieces

/-!
  # The Taproot parts of the RV64 VerifyWitnessProgram code

  These parts handle version 1 with a program of 32 bytes. The proofs run
  one part at a time, as they do for version 0.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CoreWitness (programEntry)

set_option maxRecDepth 65536

private def routeRaw := isa_region coreRV64VerifyWitnessProgram 176 242
private def itemsRaw := isa_region coreRV64VerifyWitnessProgram 870 144
private def keyRaw := isa_region coreRV64VerifyWitnessProgram 1014 58
private def annexRaw := isa_region coreRV64VerifyWitnessProgram 1072 108
private def commitRaw := isa_region coreRV64VerifyWitnessProgram 1188 354
private def leafRaw := isa_region coreRV64VerifyWitnessProgram 1542 292

/-- The tests for the version, the size, the wrapping and the flag, and the
false result of an unknown leaf version. -/
def routeCode := routeRaw.val

/-- The tests for the number of items, the annex and the control block. -/
def itemsCode := itemsRaw.val

/-- The call of the signature check for the key path. -/
def keyCode := keyRaw.val

/-- The hash of the annex. -/
def annexCode := annexRaw.val

/-- The leaf hash, the check of the commitment and the choice by the leaf
version. -/
def commitCode := commitRaw.val

/-- The copy of a tapscript, the size of the witness and the call. -/
def leafCode := leafRaw.val

/-- The Taproot parts of VerifyWitnessProgram. -/
inductive Piece where
  /-- The tests for the version, the size, the wrapping and the flag. -/
  | route
  /-- The tests for the number of items, the annex and the control block. -/
  | items
  /-- The call of the signature check for the key path. -/
  | key
  /-- The hash of the annex. -/
  | annex
  /-- The leaf hash, the check of the commitment and the choice by the leaf
  version. -/
  | commit
  /-- The copy of a tapscript, the size of the witness and the call. -/
  | leaf

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .route => 176
  | .items => 870
  | .key => 1014
  | .annex => 1072
  | .commit => 1188
  | .leaf => 1542

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := programEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .route => routeCode
  | .items => itemsCode
  | .key => keyCode
  | .annex => annexCode
  | .commit => commitCode
  | .leaf => leafCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreRV64VerifyWitnessProgram.size ∧
      k.image = region coreRV64VerifyWitnessProgram k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, routeRaw.property⟩
  · exact ⟨_, by decide +kernel, itemsRaw.property⟩
  · exact ⟨_, by decide +kernel, keyRaw.property⟩
  · exact ⟨_, by decide +kernel, annexRaw.property⟩
  · exact ⟨_, by decide +kernel, commitRaw.property⟩
  · exact ⟨_, by decide +kernel, leafRaw.property⟩

/-- Every part starts at an instruction address. -/
private theorem Piece.even (k : Piece) : k.base.toNat % 2 = 0 := by cases k <;> decide

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem linkedPiece (h : CoreWitness.Linked p m) (k : Piece) :
    Mapped k.base k.image m ∧ TextAccess p k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .program).1 _ _, ?_⟩
  rw [region_size fits]
  exact ⟨k.even, (h .program).2.2.field k.offset n fits⟩

/-- A jump into another part goes on there. -/
theorem enterPiece {pc : Word} {r : Nat → Word} {post : State → Prop} (k : Piece) (j : Nat)
    (h : CoreWitness.Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → TextAccess p k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, m⟩ post) :
    CheckedArrives p ⟨pc, r, m⟩ post :=
  at_ ▸ next (linkedPiece h k).1 (linkedPiece h k).2

end BtcLean.Impl.ISA.RV64.CoreTaproot
