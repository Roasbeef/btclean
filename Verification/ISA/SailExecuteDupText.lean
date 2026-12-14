import SailExecuteReturnLoaded
import BtcLean.Impl.ISA.RV64.EngineWitnessDup

/-!
  # Adjacent DropN and DupN in the RV64 Sail image

  DropN ends exactly where DupN begins. A single image covers all
  halfword fetches, including a 32-bit fetch across that boundary.

  Checked claims:
  * The two linked symbols contribute 160 and 430 bytes.
  * The combined image agrees with Sail at every decodable halfword.
  * Its interval is strictly separated from all other images.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

/-- Preserve the file-backed order, including both sides of the join. -/
def dupText := btcdRV64DropN ++ btcdRV64DupN

/-- The joined pair replaces the original standalone DropN interval. -/
inductive DupImages : Word → Array (BitVec 8) → Prop where
  | prior {a code} : ReturnImages a code → a ≠ btcdRV64DropNBase → DupImages a code
  | pair : DupImages btcdRV64DropNBase dupText

/-- The two adjacent helpers occupy exactly 590 bytes together. -/
theorem dup_adjacent : btcdRV64DropNBase.toNat + btcdRV64DropN.size = btcdRV64DupNBase.toNat ∧
    btcdRV64DropN.size = 160 ∧ btcdRV64DupN.size = 430 ∧ dupText.size = 590 := by
  decide +kernel

/-- Every constructor and push symbol remains available. -/
theorem dup_extends : ExecSubset DupImages := by
  intro a code h
  exact .prior (.prior h) (by cases h <;> decide)

/-- The joined image checks the final halfword of DropN against the
actual first bytes of DupN. -/
theorem dup_fetches : everyHalfword dupText 0 (dupText.size / 2) = true := by
  decide +kernel

private theorem apart {a : Word} {code : Array (BitVec 8)}
    (h : ReturnImages a code) (ne : a ≠ btcdRV64DropNBase) :
    a.toNat + code.size < btcdRV64DropNBase.toNat ∨
      btcdRV64DropNBase.toNat + dupText.size < a.toNat := by
  rw [dup_adjacent.2.2.2]
  cases h
  · cases ‹ExecuteImages _ _› <;> decide +kernel
  · exact False.elim (ne rfl)
  all_goals decide +kernel

/-- The joined image meets no other executable interval. -/
theorem dup_gap : Gapped DupImages := by
  intro a left b right ha hb
  cases ha <;> cases hb
  · exact return_gap _ _ _ _ ‹_› ‹_›
  · exact .inr (apart ‹_› ‹_›)
  · exact .inr (apart ‹_› ‹_›).symm
  exact .inl ⟨rfl, rfl⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.dup_adjacent
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.dup_extends
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.dup_fetches
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.dup_gap

end BtcLean.Impl.ISA.RV64.SailCheck
