import BtcLean.Impl.ISA.RegionLiteral
import BtcLean.Impl.ISA.X86.InterpreterLinked

/-!
  # Parts of the x86-64 VerifyScript code

  The proofs run one part of VerifyScript at a time. Each part is a small
  literal that the kernel compares with the linked image.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.Interpreter (Linked)

set_option maxRecDepth 65536

/-- The entry of VerifyScript. -/
abbrev verifyEntry : Word := coreAMD64VerifyScriptBase

private def startRaw := isa_region coreAMD64VerifyScript 0 408
private def lockRaw := isa_region coreAMD64VerifyScript 408 237
private def freeRaw := isa_region coreAMD64VerifyScript 645 228
private def topRaw := isa_region coreAMD64VerifyScript 873 271
private def copyRaw := isa_region coreAMD64VerifyScript 1216 242
private def testRaw := isa_region coreAMD64VerifyScript 1458 231
private def programRaw := isa_region coreAMD64VerifyScript 1791 262
private def redeemRaw := isa_region coreAMD64VerifyScript 2104 568
private def verdictRaw := isa_region coreAMD64VerifyScript 2672 298
private def lastRaw := isa_region coreAMD64VerifyScript 3464 247

/-- The prologue, the first call and the test for a stack copy. -/
def startCode := startRaw.val

/-- The second call and the result of a false top element. -/
def lockCode := lockRaw.val

/-- The release of both stacks and the epilogue. -/
def freeCode := freeRaw.val

/-- The first Boolean test, the success exit and the common exit. -/
def topCode := topRaw.val

/-- The copy of the script stack. -/
def copyCode := copyRaw.val

/-- The test for a script hash and the exit for a witness. -/
def testCode := testRaw.val

/-- The first test for a witness program. -/
def programCode := programRaw.val

/-- The push-only test, the redeem script and its call. -/
def redeemCode := redeemRaw.val

/-- The second Boolean test and its exits. -/
def verdictCode := verdictRaw.val

/-- The release of the redeem script and the exit after it. -/
def lastCode := lastRaw.val

/-- The parts of VerifyScript that a script hash spend can reach. -/
inductive Piece where
  /-- The prologue, the first call and the test for a stack copy. -/
  | start
  /-- The second call and the result of a false top element. -/
  | lock
  /-- The release of both stacks and the epilogue. -/
  | free
  /-- The first Boolean test, the success exit and the common exit. -/
  | top
  /-- The copy of the script stack. -/
  | copy
  /-- The test for a script hash and the exit for a witness. -/
  | test
  /-- The first test for a witness program. -/
  | program
  /-- The push-only test, the redeem script and its call. -/
  | redeem
  /-- The second Boolean test and its exits. -/
  | verdict
  /-- The release of the redeem script and the exit after it. -/
  | last

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .start => 0
  | .lock => 408
  | .free => 645
  | .top => 873
  | .copy => 1216
  | .test => 1458
  | .program => 1791
  | .redeem => 2104
  | .verdict => 2672
  | .last => 3464

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := verifyEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .start => startCode
  | .lock => lockCode
  | .free => freeCode
  | .top => topCode
  | .copy => copyCode
  | .test => testCode
  | .program => programCode
  | .redeem => redeemCode
  | .verdict => verdictCode
  | .last => lastCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreAMD64VerifyScript.size ∧
      k.image = region coreAMD64VerifyScript k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, startRaw.property⟩
  · exact ⟨_, by decide +kernel, lockRaw.property⟩
  · exact ⟨_, by decide +kernel, freeRaw.property⟩
  · exact ⟨_, by decide +kernel, topRaw.property⟩
  · exact ⟨_, by decide +kernel, copyRaw.property⟩
  · exact ⟨_, by decide +kernel, testRaw.property⟩
  · exact ⟨_, by decide +kernel, programRaw.property⟩
  · exact ⟨_, by decide +kernel, redeemRaw.property⟩
  · exact ⟨_, by decide +kernel, verdictRaw.property⟩
  · exact ⟨_, by decide +kernel, lastRaw.property⟩

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem linkedPiece (h : Linked p m) (k : Piece) :
    Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .verify).1 _ _, ?_⟩
  rw [region_size fits]
  exact (h .verify).2.field k.offset n fits

/-- A jump into another part goes on there. -/
theorem enterPiece {pc fs : Word} {r : Nat → Word} {f : Flags} {post : State → Prop} (k : Piece)
    (j : Nat) (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → UserSpan p.executable k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, f, m, fs⟩ post) :
    CheckedArrives p ⟨pc, r, f, m, fs⟩ post :=
  at_ ▸ next (linkedPiece h k).1 (linkedPiece h k).2

end BtcLean.Impl.ISA.X86.ScriptHash
