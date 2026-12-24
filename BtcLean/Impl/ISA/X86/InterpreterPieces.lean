import BtcLean.Impl.ISA.RegionLiteral
import BtcLean.Impl.ISA.X86.InterpreterLinked

/-!
  # Parts of the x86-64 EvalScript code

  EvalScript has more than 25000 bytes. The proofs run one part of it at a
  time. Each part is a small literal that the kernel compares with the
  linked image.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

private def loopRaw := isa_region coreAMD64EvalScript 490 1746
private def tailRaw := isa_region coreAMD64EvalScript 8016 647
private def dupRaw := isa_region coreAMD64EvalScript 6656 258
private def midRaw := isa_region coreAMD64EvalScript 9663 744
private def hashRaw := isa_region coreAMD64EvalScript 2564 534
private def digestRaw := isa_region coreAMD64EvalScript 9523 140
private def startRaw := isa_region coreAMD64EvalScript 0 490
private def equalRaw := isa_region coreAMD64EvalScript 3342 146
private def shortRaw := isa_region coreAMD64EvalScript 10860 540
private def compareRaw := isa_region coreAMD64EvalScript 17729 459
private def verifyRaw := isa_region coreAMD64EvalScript 12710 37
private def checkRaw := isa_region coreAMD64EvalScript 13627 505

/-- The loop, the push opcodes and the common exit. -/
def loopCode := loopRaw.val

/-- The success exit, the copy of a single byte and the second half of DUP. -/
def tailCode := tailRaw.val

/-- The first half of DUP. -/
def dupCode := dupRaw.val

/-- The short copies of DUP and the exit for a short stack. -/
def midCode := midRaw.val

/-- The hash opcodes. -/
def hashCode := hashRaw.val

/-- The two digests of HASH160. -/
def digestCode := digestRaw.val

/-- The prologue. -/
def startCode := startRaw.val

/-- The size tests of EQUAL, EQUALVERIFY and CHECKSIG. -/
def equalCode := equalRaw.val

/-- Exits for a short stack. -/
def shortCode := shortRaw.val

/-- The body of EQUAL and EQUALVERIFY. -/
def compareCode := compareRaw.val

/-- The end of a VERIFY opcode that succeeds. -/
def verifyCode := verifyRaw.val

/-- The body of CHECKSIG. -/
def checkCode := checkRaw.val

/-- The parts of EvalScript that a simple script can reach. -/
inductive Piece where
  /-- The loop, the push opcodes and the common exit. -/
  | loop
  /-- The success exit, the copy of a single byte and the second half of DUP. -/
  | tail
  /-- The first half of DUP. -/
  | dup
  /-- The short copies of DUP and the exit for a short stack. -/
  | mid
  /-- The hash opcodes. -/
  | hash
  /-- The two digests of HASH160. -/
  | digest
  /-- The prologue. -/
  | start
  /-- The size tests of EQUAL, EQUALVERIFY and CHECKSIG. -/
  | equal
  /-- Exits for a short stack. -/
  | short
  /-- The body of EQUAL and EQUALVERIFY. -/
  | compare
  /-- The end of a VERIFY opcode that succeeds. -/
  | verify
  /-- The body of CHECKSIG. -/
  | check

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .loop => 490
  | .tail => 8016
  | .dup => 6656
  | .mid => 9663
  | .hash => 2564
  | .digest => 9523
  | .start => 0
  | .equal => 3342
  | .short => 10860
  | .compare => 17729
  | .verify => 12710
  | .check => 13627

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := coreAMD64EvalScriptBase + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .loop => loopCode
  | .tail => tailCode
  | .dup => dupCode
  | .mid => midCode
  | .hash => hashCode
  | .digest => digestCode
  | .start => startCode
  | .equal => equalCode
  | .short => shortCode
  | .compare => compareCode
  | .verify => verifyCode
  | .check => checkCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreAMD64EvalScript.size ∧
      k.image = region coreAMD64EvalScript k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, loopRaw.property⟩
  · exact ⟨_, by decide +kernel, tailRaw.property⟩
  · exact ⟨_, by decide +kernel, dupRaw.property⟩
  · exact ⟨_, by decide +kernel, midRaw.property⟩
  · exact ⟨_, by decide +kernel, hashRaw.property⟩
  · exact ⟨_, by decide +kernel, digestRaw.property⟩
  · exact ⟨_, by decide +kernel, startRaw.property⟩
  · exact ⟨_, by decide +kernel, equalRaw.property⟩
  · exact ⟨_, by decide +kernel, shortRaw.property⟩
  · exact ⟨_, by decide +kernel, compareRaw.property⟩
  · exact ⟨_, by decide +kernel, verifyRaw.property⟩
  · exact ⟨_, by decide +kernel, checkRaw.property⟩

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem Linked.piece (h : Linked p m) (k : Piece) :
    Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .eval).1 _ _, ?_⟩
  rw [region_size fits]
  exact (h .eval).2.field k.offset n fits

/-- A jump into another part goes on there. -/
theorem enterPiece {pc fs : Word} {r : Nat → Word} {f : Flags} {post : State → Prop} (k : Piece)
    (j : Nat) (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → UserSpan p.executable k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, f, m, fs⟩ post) :
    CheckedArrives p ⟨pc, r, f, m, fs⟩ post :=
  at_ ▸ next (h.piece k).1 (h.piece k).2

end BtcLean.Impl.ISA.X86.Interpreter
