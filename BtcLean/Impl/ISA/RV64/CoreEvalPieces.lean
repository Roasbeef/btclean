import BtcLean.Impl.ISA.RegionLiteral
import BtcLean.Impl.ISA.RV64.CoreEvalLinked

/-!
  # Parts of the RV64 EvalScript code

  EvalScript has more than 17000 bytes. The proofs run one part of it at a
  time. Each part is a small literal that the kernel compares with the
  linked image.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

private def loopRaw := isa_region coreRV64EvalScript 236 1184
private def startRaw := isa_region coreRV64EvalScript 0 236
private def hashRaw := isa_region coreRV64EvalScript 1630 658
private def countRaw := isa_region coreRV64EvalScript 3884 20
private def dupRaw := isa_region coreRV64EvalScript 4600 186
private def compareRaw := isa_region coreRV64EvalScript 6162 284
private def checkRaw := isa_region coreRV64EvalScript 7310 318
private def midRaw := isa_region coreRV64EvalScript 10380 1320
private def lateRaw := isa_region coreRV64EvalScript 12724 1014
private def tailRaw := isa_region coreRV64EvalScript 13908 1024
private def lastRaw := isa_region coreRV64EvalScript 15818 22
private def sizesRaw := isa_region coreRV64EvalScript 5584 40
private def highRaw := isa_region coreRV64EvalScript 15438 14

/-- The entry of the loop, the loop, the push opcodes and the common exit. -/
def loopCode := loopRaw.val

/-- The prologue. -/
def startCode := startRaw.val

/-- The hash opcodes and the size tests of EQUAL and CHECKSIG. -/
def hashCode := hashRaw.val

/-- The count of the elements after a handler. -/
def countCode := countRaw.val

/-- DUP. -/
def dupCode := dupRaw.val

/-- The body of EQUAL and EQUALVERIFY. -/
def compareCode := compareRaw.val

/-- The body of CHECKSIG. -/
def checkCode := checkRaw.val

/-- The success exit and rare cases of several handlers. -/
def midCode := midRaw.val

/-- The digests of HASH160 and pushes of short elements. -/
def lateCode := lateRaw.val

/-- Exits for a short stack and copies of a single byte. -/
def tailCode := tailRaw.val

/-- The error of EQUALVERIFY. -/
def lastCode := lastRaw.val

/-- The errors for a long element and a large stack. -/
def sizesCode := sizesRaw.val

/-- The way of high opcodes to the jump table. -/
def highCode := highRaw.val

/-- The parts of EvalScript that a simple script can reach. -/
inductive Piece where
  /-- The entry of the loop, the loop, the push opcodes and the common exit. -/
  | loop
  /-- The prologue. -/
  | start
  /-- The hash opcodes and the size tests of EQUAL and CHECKSIG. -/
  | hash
  /-- The count of the elements after a handler. -/
  | count
  /-- DUP. -/
  | dup
  /-- The body of EQUAL and EQUALVERIFY. -/
  | compare
  /-- The body of CHECKSIG. -/
  | check
  /-- The success exit and rare cases of several handlers. -/
  | mid
  /-- The digests of HASH160 and pushes of short elements. -/
  | late
  /-- Exits for a short stack and copies of a single byte. -/
  | tail
  /-- The error of EQUALVERIFY. -/
  | last
  /-- The errors for a long element and a large stack. -/
  | sizes
  /-- The way of high opcodes to the jump table. -/
  | high

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .loop => 236
  | .start => 0
  | .hash => 1630
  | .count => 3884
  | .dup => 4600
  | .compare => 6162
  | .check => 7310
  | .mid => 10380
  | .late => 12724
  | .tail => 13908
  | .last => 15818
  | .sizes => 5584
  | .high => 15438

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := coreRV64EvalScriptBase + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .loop => loopCode
  | .start => startCode
  | .hash => hashCode
  | .count => countCode
  | .dup => dupCode
  | .compare => compareCode
  | .check => checkCode
  | .mid => midCode
  | .late => lateCode
  | .tail => tailCode
  | .last => lastCode
  | .sizes => sizesCode
  | .high => highCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreRV64EvalScript.size ∧
      k.image = region coreRV64EvalScript k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, loopRaw.property⟩
  · exact ⟨_, by decide +kernel, startRaw.property⟩
  · exact ⟨_, by decide +kernel, hashRaw.property⟩
  · exact ⟨_, by decide +kernel, countRaw.property⟩
  · exact ⟨_, by decide +kernel, dupRaw.property⟩
  · exact ⟨_, by decide +kernel, compareRaw.property⟩
  · exact ⟨_, by decide +kernel, checkRaw.property⟩
  · exact ⟨_, by decide +kernel, midRaw.property⟩
  · exact ⟨_, by decide +kernel, lateRaw.property⟩
  · exact ⟨_, by decide +kernel, tailRaw.property⟩
  · exact ⟨_, by decide +kernel, lastRaw.property⟩
  · exact ⟨_, by decide +kernel, sizesRaw.property⟩
  · exact ⟨_, by decide +kernel, highRaw.property⟩

/-- Every part starts at an instruction address. -/
private theorem Piece.even (k : Piece) : k.base.toNat % 2 = 0 := by cases k <;> decide

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem Linked.piece (h : Linked p m) (k : Piece) :
    Mapped k.base k.image m ∧ TextAccess p k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .eval).1 _ _, ?_⟩
  rw [region_size fits]
  exact ⟨k.even, (h .eval).2.2.field k.offset n fits⟩

/-- A jump into another part goes on there. -/
theorem enterPiece {pc : Word} {r : Nat → Word} {post : State → Prop} (k : Piece) (j : Nat)
    (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → TextAccess p k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, m⟩ post) :
    CheckedArrives p ⟨pc, r, m⟩ post :=
  at_ ▸ next (h.piece k).1 (h.piece k).2

end BtcLean.Impl.ISA.RV64.CoreEval
