import BtcLean.Impl.ISA.Core.CacheTableFields

/-!
  # The ranges that a new cache entry changes

  A new entry changes the lock, the counter, the entries, their marks and the
  words with their ages.

  Checked claims:
  * These ranges are parts of the table.
  * Code that does not see the table does not see them.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word)

variable {T : CacheTable}

/-- The ranges that a new entry changes are parts of the table. -/
theorem CacheTable.moving_part : ∀ r ∈ T.moving, ∃ s ∈ T.regions, Part r s := by
  have inner {o : Word} {n : Nat} (fit : (o - 208#64).toNat + n ≤ 152) :
      ∃ s ∈ T.regions, Part (T.place + o, n) s := ⟨T.object, by simp, .offsets fit⟩
  simp only [CacheTable.moving, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨inner (by decide), inner (by decide), ⟨_, by simp, .refl⟩, ⟨_, by simp, .refl⟩,
    ⟨_, by simp, .refl⟩⟩

/-- What the table has is out of sight. -/
theorem CacheTable.moving_hidden {x : Word} (out : Outside T.regions x) : Outside T.moving x := by
  intro r mem
  obtain ⟨s, own, part⟩ := CacheTable.moving_part r mem
  by_contra! lt
  exact absurd (part x lt) (Nat.not_lt.mpr (out s own))

end BtcLean.Impl.ISA.Core
