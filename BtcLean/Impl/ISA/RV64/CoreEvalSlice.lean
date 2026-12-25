import BtcLean.Impl.ISA.RegionLiteral
import BtcLean.Impl.ISA.RV64.CoreEvalLinked

/-!
  # Further parts of the RV64 EvalScript code

  `Piece` lists the parts of EvalScript that the loop and the single-key
  templates use. The proof of another opcode names its own parts as slices,
  so a new opcode does not change the common list.

  Checked claims:
  * `Linked.slice`: every slice is mapped and executable at its place.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages

/-- A part of EvalScript as a literal. -/
structure Slice where
  /-- The offset of the part. -/
  offset : Nat
  /-- Its bytes. -/
  code : Array (BitVec 8)
  /-- It starts at an instruction address. -/
  even : (coreRV64EvalScriptBase + BitVec.ofNat 64 offset).toNat % 2 = 0
  /-- Its bytes are the bytes of the function there. -/
  equal : ∃ n, offset + n ≤ coreRV64EvalScript.size ∧ code = region coreRV64EvalScript offset n

/-- The linked address of the part. -/
def Slice.base (s : Slice) : Word := coreRV64EvalScriptBase + BitVec.ofNat 64 s.offset

variable {p : Permissions} {m : Memory}

/-- Every slice is mapped and executable. -/
theorem Linked.slice (h : Linked p m) (s : Slice) :
    Mapped s.base s.code m ∧ TextAccess p s.base s.code.size := by
  obtain ⟨n, fits, eq⟩ := s.equal
  rw [eq]
  refine ⟨region_mapped (h .eval).1 _ _, ?_⟩
  rw [region_size fits]
  exact ⟨s.even, (h .eval).2.2.field s.offset n fits⟩

/-- A run continues in a slice. The caller names the bytes, so that the
block tactic finds the literal. -/
theorem enterSlice {pc : Word} {r : Nat → Word} {post : State → Prop} (s : Slice)
    (code : Array (BitVec 8)) (j : Nat) (h : Linked p m) (same : s.code = code)
    (at_ : pc = s.base + BitVec.ofNat 64 j)
    (next : Mapped s.base code m → TextAccess p s.base code.size →
      CheckedArrives p ⟨s.base + BitVec.ofNat 64 j, r, m⟩ post) :
    CheckedArrives p ⟨pc, r, m⟩ post := by
  subst same
  exact at_ ▸ next (h.slice s).1 (h.slice s).2

end BtcLean.Impl.ISA.RV64.CoreEval
