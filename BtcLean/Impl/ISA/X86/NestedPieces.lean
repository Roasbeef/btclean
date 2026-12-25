import BtcLean.Impl.ISA.X86.ScriptHashPieces

/-!
  # The nested witness branch in the code of VerifyScript on x86-64

  If the redeem script is a witness program, VerifyScript builds the push of
  the redeem script, compares it with the unlocking script and runs the
  program. The code for this has two parts.

  Checked claims:
  * Both parts are mapped and executable at their places in the function.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.Interpreter (Linked)

set_option maxRecDepth 65536

private def nestedRaw := isa_region coreAMD64VerifyScript 2953 511
private def outsideRaw := isa_region coreAMD64VerifyScript 3550 261

/-- The push, the comparison, the call of VerifyWitnessProgram and its
return. -/
def nestedCode := nestedRaw.val

/-- The branches for scripts in blocks and for a mismatch. -/
def outsideCode := outsideRaw.val

/-- The two parts of the branch. -/
inductive NestedPiece where
  /-- From the return of IsWitnessProgram to the success exit. -/
  | nested
  /-- The branches for scripts in blocks and for a mismatch. -/
  | outside

/-- The offset of the part. -/
def NestedPiece.offset : NestedPiece → Nat
  | .nested => 2953
  | .outside => 3550

/-- The linked address of the part. -/
def NestedPiece.base (k : NestedPiece) : Word := verifyEntry + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def NestedPiece.image : NestedPiece → Array (BitVec 8)
  | .nested => nestedCode
  | .outside => outsideCode

/-- Each part is a slice of the function. -/
private theorem NestedPiece.slice (k : NestedPiece) :
    ∃ n, k.offset + n ≤ coreAMD64VerifyScript.size ∧
      k.image = region coreAMD64VerifyScript k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, nestedRaw.property⟩
  · exact ⟨_, by decide +kernel, outsideRaw.property⟩

variable {p : Permissions} {m : Memory}

/-- Both parts are mapped and executable. -/
theorem linkedNested (h : Linked p m) (k : NestedPiece) :
    Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .verify).1 _ _, ?_⟩
  rw [region_size fits]
  exact (h .verify).2.field k.offset n fits

/-- A jump into the other part goes on there. -/
theorem enterNested {pc fs : Word} {r : Nat → Word} {f : Flags} {post : State → Prop}
    (k : NestedPiece) (j : Nat) (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → UserSpan p.executable k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, f, m, fs⟩ post) :
    CheckedArrives p ⟨pc, r, f, m, fs⟩ post :=
  at_ ▸ next (linkedNested h k).1 (linkedNested h k).2

end BtcLean.Impl.ISA.X86.ScriptHash
