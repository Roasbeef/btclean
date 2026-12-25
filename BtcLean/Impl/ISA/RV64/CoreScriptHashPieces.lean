import BtcLean.Impl.ISA.RV64.CoreEvalLinked
import BtcLean.Impl.ISA.RegionLiteral

/-!
  # Parts of the RV64 VerifyScript code

  The proofs run one part of VerifyScript at a time. Each part is a small
  literal that the kernel compares with the linked image.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open CoreEval (Linked)

set_option maxRecDepth 65536

/-- The linked entry of VerifyScript. -/
abbrev verifyEntry : Word := coreRV64VerifyScriptBase

private def startRaw := isa_region coreRV64VerifyScript 0 548
private def testsRaw := isa_region coreRV64VerifyScript 610 438
private def redeemRaw := isa_region coreRV64VerifyScript 1048 612
private def lastRaw := isa_region coreRV64VerifyScript 2010 26

/-- The prologue, the first two scripts, the release of both stacks and the epilogue. -/
def startCode := startRaw.val

/-- The first Boolean test, the copy of the stack and the last tests. -/
def testsCode := testsRaw.val

/-- The witness program test, the redeem script and its call. -/
def redeemCode := redeemRaw.val

/-- The release of the redeem script after the second witness program test. -/
def lastCode := lastRaw.val

/-- The parts of VerifyScript that a script hash spend can reach. -/
inductive Piece where
  /-- The prologue, the first two scripts, the release of both stacks and the epilogue. -/
  | start
  /-- The first Boolean test, the copy of the stack and the last tests. -/
  | tests
  /-- The witness program test, the redeem script and its call. -/
  | redeem
  /-- The release of the redeem script after the second witness program test. -/
  | last

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .start => 0
  | .tests => 610
  | .redeem => 1048
  | .last => 2010

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := coreRV64VerifyScriptBase + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .start => startCode
  | .tests => testsCode
  | .redeem => redeemCode
  | .last => lastCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreRV64VerifyScript.size ∧
      k.image = region coreRV64VerifyScript k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, startRaw.property⟩
  · exact ⟨_, by decide +kernel, testsRaw.property⟩
  · exact ⟨_, by decide +kernel, redeemRaw.property⟩
  · exact ⟨_, by decide +kernel, lastRaw.property⟩

/-- Every part starts at an instruction address. -/
private theorem Piece.even (k : Piece) : k.base.toNat % 2 = 0 := by cases k <;> decide

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem linkedPiece (h : Linked p m) (k : Piece) :
    Mapped k.base k.image m ∧ TextAccess p k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .verify).1 _ _, ?_⟩
  rw [region_size fits]
  exact ⟨k.even, (h .verify).2.2.field k.offset n fits⟩

/-- A jump into another part goes on there. -/
theorem enterPiece {pc : Word} {r : Nat → Word} {post : State → Prop} (k : Piece) (j : Nat)
    (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → TextAccess p k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, m⟩ post) :
    CheckedArrives p ⟨pc, r, m⟩ post :=
  at_ ▸ next (linkedPiece h k).1 (linkedPiece h k).2

end BtcLean.Impl.ISA.RV64.CoreScriptHash
