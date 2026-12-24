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
private def tailRaw := isa_region coreAMD64EvalScript 8016 176

/-- The loop, the push opcodes and the common exit. -/
def loopCode := loopRaw.val

/-- The success exit and the copy of a single byte. -/
def tailCode := tailRaw.val

/-- The parts of EvalScript that a simple script can reach. -/
inductive Piece where
  /-- The loop, the push opcodes and the common exit. -/
  | loop
  /-- The success exit and the copy of a single byte. -/
  | tail

/-- The offset of the part. -/
def Piece.offset : Piece → Nat
  | .loop => 490
  | .tail => 8016

/-- The linked address of the part. -/
def Piece.base (k : Piece) : Word := coreAMD64EvalScriptBase + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Piece.image : Piece → Array (BitVec 8)
  | .loop => loopCode
  | .tail => tailCode

/-- Each part is a slice of the function. -/
private theorem Piece.slice (k : Piece) :
    ∃ n, k.offset + n ≤ coreAMD64EvalScript.size ∧
      k.image = region coreAMD64EvalScript k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, loopRaw.property⟩
  · exact ⟨_, by decide +kernel, tailRaw.property⟩

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem Linked.piece (h : Linked p m) (k : Piece) :
    Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .eval).1 _ _, ?_⟩
  rw [region_size fits]
  exact (h .eval).2.field k.offset n fits

end BtcLean.Impl.ISA.X86.Interpreter
