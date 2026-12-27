import BtcLean.Impl.ISA.X86.GoNew

/-!
  # A longer table of slice headers on RV64

  The main stack of btcd starts with room for 1,003 items. If a witness has more
  items, setStack asks growslice for a longer table. This record states what the
  new table holds. Its capacity stays open. Go adds at least a quarter to a table
  of this size, and it never more than doubles it.

  Checked claims:
  * The new table belongs to the routine that asked for it.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

/-- The table at `new` has room for `cap` rows of 24 bytes, and it starts with the `n` rows of
the table at `old`. -/
structure Retabled (p : Permissions) (H : GoHeap) (old new : Word) (n cap : Nat)
    (m heap : Memory) : Prop where
  /-- Go adds at least a quarter, and at most it doubles the table. -/
  size : n + n / 4 ≤ cap ∧ cap ≤ 2 * n
  /-- The table is new. -/
  fresh : New p H new (24 * cap) m heap
  /-- It is aligned. -/
  lined : new.toNat % 8 = 0
  /-- The old rows. -/
  copied : ∀ i, i < 24 * n → heap (new + word i) = m (old + word i)

/-- The old rows may be read at an earlier time. -/
theorem Retabled.before {p : Permissions} {H : GoHeap} {old new : Word} {n cap cost : Nat}
    {first m heap : Memory} (h : Retabled p H old new n cap m heap) (grown : H.Grown cost first m)
    (same : ∀ i, i < 24 * n → m (old + word i) = first (old + word i)) :
    Retabled p H old new n cap first heap :=
  { h with
    fresh := h.fresh.before grown
    copied := fun i lt => (h.copied i lt).trans (same i lt) }

end BtcLean.Impl.ISA.RV64
