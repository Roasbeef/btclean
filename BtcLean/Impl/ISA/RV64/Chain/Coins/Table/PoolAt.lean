import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolHeld

/-!
# The memory pool of a coin cache between two calls

The object of the pool has the bounds of the unused end of the last chunk.

Checked claims:

* `PoolAt.through`: the pool survives a step that changes only cells in use and other memory.
* `PoolAt.perm`: the order of the cells in use does not matter.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The pool at `P`. The cells `cells` are in use, the cells `free` are not, and `rest` is the
end of the last chunk. -/
structure PoolAt (p : Permissions) (H : Heap (Data p)) (P : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (m : Memory) : Prop extends PoolHeld p H P cells free rest links chunks m where
  /-- The start of the unused end. -/
  start : readLE m (P + 184#64) 8 = rest.1
  /-- The limit of the unused end. -/
  stop : readLE m (P + 192#64) 8 = rest.1 + BitVec.ofNat 64 rest.2

variable {p : Permissions} {H : Heap (Data p)} {P : Word} {cells free : List (Word × Nat)}
  {rest : Word × Nat} {links chunks F T : List (Word × Nat)} {R : Memory → Nat → Prop}
  {k : Nat} {m heap : Memory}

/-- The pool survives a step that leaves its blocks alone or changes cells in use. -/
theorem PoolAt.through (h : PoolAt p H P cells free rest links chunks m)
    (step : Through H R F T k m heap) (away : ∀ q ∈ F, ∀ f ∈ poolParts P links chunks, Apart q f)
    (off : ∀ q ∈ T, (∃ c ∈ cells, Part q c) ∨ ∀ f ∈ poolParts P links chunks, Apart q f) :
    PoolAt p H P cells free rest links chunks heap := by
  have copy : Copy m heap P P 200 :=
    h.copies (X := []) step away off (.head _) .refl (by simp)
  exact ⟨h.toPoolHeld.through step away off,
    (read_copied (copy_slice copy (o := 184) (k := 8) (by omega))).trans h.start,
    (read_copied (copy_slice copy (o := 192) (k := 8) (by omega))).trans h.stop⟩

/-- The order of the cells in use does not matter. -/
theorem PoolAt.perm {cells' : List (Word × Nat)} (h : PoolAt p H P cells free rest links chunks m)
    (order : cells'.Perm cells) : PoolAt p H P cells' free rest links chunks m :=
  have all : (rest :: (free ++ cells')).Perm (rest :: (free ++ cells)) :=
    .cons _ (order.append_left free)
  { h with
    inside := fun c mem => h.inside c (all.mem_iff.mp mem)
    apart := (all.pairwise_iff fun gap => gap.symm).mpr h.apart }

end BtcLean.Impl.ISA.RV64.Chain
