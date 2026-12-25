import BtcLean.Impl.ISA.RV64.ExecuteHashFrame

/-!
  # The engine fields that an opcode keeps on RV64

  Checked claims:
  * The fields outside the tokenizer, the opcode index, the stack length and
    the operation count are kept by one step, and by two steps in a row.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap out : Memory} {vm : Word}

/-- The fields outside the tokenizer, the opcode index, the stack length and
the operation count are equal in both memories. The offsets 168 to 176, the
position of the last OP_CODESEPARATOR, are included. -/
def EngineKept (vm : Word) (m heap : Memory) : Prop :=
  ∀ off k : Nat, off + k ≤ 440 → off + k ≤ 160 ∨ 168 ≤ off ∧ off + k ≤ 176 ∨ 264 ≤ off →
    off + k ≤ 296 ∨ 304 ≤ off → off + k ≤ 376 ∨ 384 ≤ off →
    readLE heap (vm + word off) k = readLE m (vm + word off) k

/-- No change. -/
theorem EngineKept.refl : EngineKept vm m m := fun _ _ _ _ _ _ => rfl

/-- Two changes in a row. -/
theorem EngineKept.trans (h : EngineKept vm m heap) (l : EngineKept vm heap out) :
    EngineKept vm m out :=
  fun off k fits a b c => (l off k fits a b c).trans (h off k fits a b c)

/-- A field misses a word of the same engine. -/
theorem field_apart {off k at_ size : Nat} (fits : off + k ≤ 440)
    (gap : off + k ≤ at_ ∨ at_ + size ≤ off) (inner : at_ + size ≤ 440) :
    DisjointRead (vm + word at_) size (vm + word off) k := by
  refine DisjointRead.atOffsets _ fun j => ?_
  have := j.isLt
  simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.Execute
