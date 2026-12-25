import BtcLean.Impl.ISA.RegionLiteral
import BtcLean.Impl.ISA.X86.WitnessCode

/-!
  # Parts of the x86-64 ExecuteWitnessScript code

  The proofs run one part of ExecuteWitnessScript at a time. Each part is a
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

/-- The entry of ExecuteWitnessScript. -/
abbrev executeEntry : Word := coreAMD64ExecuteWitnessScriptBase

namespace Execute

private def startRaw := isa_region coreAMD64ExecuteWitnessScript 0 320
private def checkRaw := isa_region coreAMD64ExecuteWitnessScript 320 198
private def emptyRaw := isa_region coreAMD64ExecuteWitnessScript 528 46
private def callRaw := isa_region coreAMD64ExecuteWitnessScript 760 136
private def verdictRaw := isa_region coreAMD64ExecuteWitnessScript 969 128

/-- The prologue and the copy of the rows. -/
def startCode := startRaw.val

/-- The length test, the release of the copy and the epilogue. -/
def checkCode := checkRaw.val

/-- The start with an empty stack. -/
def emptyCode := emptyRaw.val

/-- The call of EvalScript, the test for one element and the copy of a single byte. -/
def callCode := callRaw.val

/-- The Boolean test of the last element. -/
def verdictCode := verdictRaw.val

/-- The parts of ExecuteWitnessScript that these spends can reach. -/
inductive Piece where
  /-- The prologue and the copy of the rows. -/
  | start
  /-- The length test, the release of the copy and the epilogue. -/
  | check
  /-- The start with an empty stack. -/
  | empty
  /-- The call of EvalScript, the test for one element and the copy of a single byte. -/
  | call
  /-- The Boolean test of the last element. -/
  | verdict

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .start => 0
  | .check => 320
  | .empty => 528
  | .call => 760
  | .verdict => 969

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := executeEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .start => startCode
  | .check => checkCode
  | .empty => emptyCode
  | .call => callCode
  | .verdict => verdictCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreAMD64ExecuteWitnessScript.size ∧
      k.image = region coreAMD64ExecuteWitnessScript k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, startRaw.property⟩
  · exact ⟨_, by decide +kernel, checkRaw.property⟩
  · exact ⟨_, by decide +kernel, emptyRaw.property⟩
  · exact ⟨_, by decide +kernel, callRaw.property⟩
  · exact ⟨_, by decide +kernel, verdictRaw.property⟩

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem linkedPiece (h : Linked p m) (k : Piece) :
    Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .script).1 _ _, ?_⟩
  rw [region_size fits]
  exact (h .script).2.field k.offset n fits

/-- A jump into another part goes on there. -/
theorem enterPiece {pc fs : Word} {r : Nat → Word} {f : Flags} {post : State → Prop} (k : Piece)
    (j : Nat) (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → UserSpan p.executable k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, f, m, fs⟩ post) :
    CheckedArrives p ⟨pc, r, f, m, fs⟩ post :=
  at_ ▸ next (linkedPiece h k).1 (linkedPiece h k).2

end Execute

end BtcLean.Impl.ISA.X86.Witness
