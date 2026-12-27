import BtcLean.Impl.ISA.RV64.CoreWitnessCode
import BtcLean.Impl.ISA.RegionLiteral

/-!
  # Parts of the RV64 ExecuteWitnessScript code

  The proofs run one part of ExecuteWitnessScript at a time. Each part is a
  small literal that the kernel compares with the linked image.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

/-- The entry of ExecuteWitnessScript. -/
abbrev executeEntry : Word := coreRV64ExecuteWitnessScriptBase

namespace Execute

private def startRaw := isa_region coreRV64ExecuteWitnessScript 0 222
private def checkRaw := isa_region coreRV64ExecuteWitnessScript 222 136
private def scanRaw := isa_region coreRV64ExecuteWitnessScript 358 120
private def callRaw := isa_region coreRV64ExecuteWitnessScript 478 150
private def verdictRaw := isa_region coreRV64ExecuteWitnessScript 628 96

/-- The prologue and the copy of the rows. -/
def startCode := startRaw.val

/-- The length test, the release of the copy and the epilogue. -/
def checkCode := checkRaw.val

/-- The scan of a tapscript for OP_SUCCESS and the limit of the stack. -/
def scanCode := scanRaw.val

/-- The call of EvalScript, the copy of a single byte, the start with an empty stack and the
two exits of the scan. -/
def callCode := callRaw.val

/-- The Boolean test of the last element. -/
def verdictCode := verdictRaw.val

/-- The parts of ExecuteWitnessScript. Version 0 does not reach the scan. -/
inductive Piece where
  /-- The prologue and the copy of the rows. -/
  | start
  /-- The length test, the release of the copy and the epilogue. -/
  | check
  /-- The scan of a tapscript for OP_SUCCESS and the limit of the stack. -/
  | scan
  /-- The call of EvalScript, the copy of a single byte, the start with an empty stack and the
  two exits of the scan. -/
  | call
  /-- The Boolean test of the last element. -/
  | verdict

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .start => 0
  | .check => 222
  | .scan => 358
  | .call => 478
  | .verdict => 628

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := executeEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .start => startCode
  | .check => checkCode
  | .scan => scanCode
  | .call => callCode
  | .verdict => verdictCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreRV64ExecuteWitnessScript.size ∧
      k.image = region coreRV64ExecuteWitnessScript k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, startRaw.property⟩
  · exact ⟨_, by decide +kernel, checkRaw.property⟩
  · exact ⟨_, by decide +kernel, scanRaw.property⟩
  · exact ⟨_, by decide +kernel, callRaw.property⟩
  · exact ⟨_, by decide +kernel, verdictRaw.property⟩

/-- Every part starts at an instruction address. -/
private theorem Piece.even (k : Piece) : k.base.toNat % 2 = 0 := by cases k <;> decide

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem linkedPiece (h : Linked p m) (k : Piece) :
    Mapped k.base k.image m ∧ TextAccess p k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .script).1 _ _, ?_⟩
  rw [region_size fits]
  exact ⟨k.even, (h .script).2.2.field k.offset n fits⟩

/-- A jump into another part goes on there. -/
theorem enterPiece {pc : Word} {r : Nat → Word} {post : State → Prop} (k : Piece) (j : Nat)
    (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → TextAccess p k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, m⟩ post) :
    CheckedArrives p ⟨pc, r, m⟩ post :=
  at_ ▸ next (linkedPiece h k).1 (linkedPiece h k).2

end Execute

end BtcLean.Impl.ISA.RV64.CoreWitness
