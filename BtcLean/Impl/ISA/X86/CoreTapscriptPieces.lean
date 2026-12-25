import BtcLean.Impl.ISA.RegionLiteral
import BtcLean.Impl.ISA.X86.WitnessScriptPieces

/-!
  # Parts of x86-64 ExecuteWitnessScript for tapscript

  For signature version 3 the function scans the script for OP_SUCCESS and
  tests the size of the stack before it runs the script. These parts are
  small literals that the kernel compares with the linked image.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.Witness (Linked executeEntry)

set_option maxRecDepth 65536

private def scanRaw := isa_region coreAMD64ExecuteWitnessScript 574 178
private def stopRaw := isa_region coreAMD64ExecuteWitnessScript 872 188

/-- The scan for OP_SUCCESS and the test of the stack size. -/
def scanCode := scanRaw.val

/-- The ends of the scan. -/
def stopCode := stopRaw.val

/-- The parts of ExecuteWitnessScript for tapscript. -/
inductive TapPiece where
  /-- The scan and the test of the stack size. -/
  | scan
  /-- The ends of the scan. -/
  | stop

/-- The offset of the part. -/
def TapPiece.offset : TapPiece → Nat
  | .scan => 574
  | .stop => 872

/-- The linked address of the part. -/
def TapPiece.base (k : TapPiece) : Word := executeEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def TapPiece.image : TapPiece → Array (BitVec 8)
  | .scan => scanCode
  | .stop => stopCode

/-- Each part is a slice of the function. -/
private theorem TapPiece.slice (k : TapPiece) :
    ∃ n, k.offset + n ≤ coreAMD64ExecuteWitnessScript.size ∧
      k.image = region coreAMD64ExecuteWitnessScript k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, scanRaw.property⟩
  · exact ⟨_, by decide +kernel, stopRaw.property⟩

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem tapPiece (h : Linked p m) (k : TapPiece) :
    Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .script).1 _ _, ?_⟩
  rw [region_size fits]
  exact (h .script).2.field k.offset n fits

/-- A jump into another part goes on there. -/
theorem enterTap {pc fs : Word} {r : Nat → Word} {f : Flags} {post : State → Prop} (k : TapPiece)
    (j : Nat) (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → UserSpan p.executable k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, f, m, fs⟩ post) :
    CheckedArrives p ⟨pc, r, f, m, fs⟩ post :=
  at_ ▸ next (tapPiece h k).1 (tapPiece h k).2

end BtcLean.Impl.ISA.X86.CoreTapscript
