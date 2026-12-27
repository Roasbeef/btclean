import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Chained

/-!
  # The buckets of a hash table

  The nodes of one bucket stand next to each other in the list of all nodes. The
  array has a word for each bucket: the address of the node in front of the
  first one, or zero if the bucket is empty.

  Checked claims:
  * `Bucket.copied`: the description survives changes elsewhere.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- Bucket `i` of the array at `b` holds the nodes `mine` out of `ks`. The word at `l`
leads to the first node of all. A node `x` belongs to the bucket `slot x`. -/
def Bucket (m : Memory) (b l : Word) (slot : Word → Nat) (ks : List Word) (i : Nat) : Prop :=
  ∃ before mine after : List Word, ks = before ++ mine ++ after ∧ (∀ x ∈ mine, slot x = i) ∧
    (∀ x ∈ before ++ after, slot x ≠ i) ∧
    readLE m (b + BitVec.ofNat 64 (8 * i)) 8 = if mine = [] then 0#64 else before.getLastD l

variable {m heap : Memory} {b l : Word} {slot : Word → Nat} {ks : List Word} {i : Nat}

/-- The bucket survives if its word does. -/
theorem Bucket.copied (h : Bucket m b l slot ks i)
    (copy : Copy m heap (b + BitVec.ofNat 64 (8 * i)) (b + BitVec.ofNat 64 (8 * i)) 8) :
    Bucket heap b l slot ks i := by
  obtain ⟨before, mine, after, order, inside, outside, first⟩ := h
  exact ⟨before, mine, after, order, inside, outside, (read_copied copy).trans first⟩

end BtcLean.Impl.ISA.RV64.Chain
