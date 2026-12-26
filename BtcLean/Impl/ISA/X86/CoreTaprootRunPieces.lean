import BtcLean.Impl.ISA.X86.WitnessProgramPieces

/-!
  # The code around the run of a tapscript in x86-64 VerifyWitnessProgram

  The function copies the script, adds up the size of the witness and calls
  ExecuteWitnessScript.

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

private def copyRaw := isa_region coreAMD64VerifyWitnessProgram 2282 164
private def moveRaw := isa_region coreAMD64VerifyWitnessProgram 2446 113
private def weightRaw := isa_region coreAMD64VerifyWitnessProgram 2559 92
private def callRaw := isa_region coreAMD64VerifyWitnessProgram 2651 109

/-- The copy of the script. -/
def copyCode := copyRaw.val

/-- The move of the copy to its object, and the size of the item count. -/
def moveCode := moveRaw.val

/-- The loop over the witness items. -/
def weightCode := weightRaw.val

/-- The call, and the jumps for a small count. -/
def callCode := callRaw.val

/-- The parts of the code around the run. -/
inductive RunPiece where
  /-- The copy of the script. -/
  | copy
  /-- The move of the copy to its object, and the size of the item count. -/
  | move
  /-- The loop over the witness items. -/
  | weight
  /-- The call, and the jumps for a small count. -/
  | call

/-- The offset of the part. -/
def RunPiece.offset : RunPiece → Nat
  | .copy => 2282
  | .move => 2446
  | .weight => 2559
  | .call => 2651

/-- The linked address of the part. -/
def RunPiece.base (k : RunPiece) : Word := programEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def RunPiece.image : RunPiece → Array (BitVec 8)
  | .copy => copyCode
  | .move => moveCode
  | .weight => weightCode
  | .call => callCode

/-- Each part is a slice of the function. -/
private theorem RunPiece.slice (k : RunPiece) :
    ∃ n, k.offset + n ≤ coreAMD64VerifyWitnessProgram.size ∧
      k.image = region coreAMD64VerifyWitnessProgram k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, copyRaw.property⟩
  · exact ⟨_, by decide +kernel, moveRaw.property⟩
  · exact ⟨_, by decide +kernel, weightRaw.property⟩
  · exact ⟨_, by decide +kernel, callRaw.property⟩

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem runPiece (h : Linked p m) (k : RunPiece) :
    Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .program).1 _ _, ?_⟩
  rw [region_size fits]
  exact (h .program).2.field k.offset n fits

/-- A jump into another part goes on there. -/
theorem enterRun {pc fs : Word} {r : Nat → Word} {f : Flags} {post : State → Prop} (k : RunPiece)
    (j : Nat) (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → UserSpan p.executable k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, f, m, fs⟩ post) :
    CheckedArrives p ⟨pc, r, f, m, fs⟩ post :=
  at_ ▸ next (runPiece h k).1 (runPiece h k).2

end BtcLean.Impl.ISA.X86.CoreTaproot
