import BtcLean.Impl.ISA.RV64.Chain.Go.Call

/-!
  # Stores to one element of an array

  A proof about a loop has to say that a store changes one element only. These rules keep
  such a fact about the current memory.

  Checked claims:
  * `Spares.of_same`, `Spares.same`: unchanged memory before and behind the store.
  * `Spares.store`: the store itself.
  * `Spares.read_part`: the other elements keep their values.
  * `leads_note`: a fact about the current memory joins the hypotheses.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)

variable {l rs : List (Word × Nat)} {m m' heap : Memory} {r q : Word × Nat} {a : Word} {n : Nat}

/-- Unchanged memory changes no element. -/
theorem Spares.of_same (h : Same r m heap) : Spares [r] rs m heap := fun _ mem x hit _ =>
  h x (List.mem_singleton.mp mem ▸ hit)

/-- The memory stays the same behind the stores. -/
theorem Spares.same (h : Spares [r] rs m m') (k : Same r m' heap) : Spares [r] rs m heap :=
  fun s mem x hit off => (k x (List.mem_singleton.mp mem ▸ hit)).trans (h s mem x hit off)

/-- A store to the element. -/
theorem Spares.store (h : Spares l rs m heap) (part : Part (a, n) q) (mem : q ∈ rs) (v : Word) :
    Spares l rs m (storeLE n heap a v) := fun s one x hit off => by
  refine Eq.trans ?_ (h s one x hit off)
  exact ite_eq_right fun own => outside_iff.mp off q mem (part x own)

/-- The store does not change another element. -/
theorem Spares.read_part {u : Word × Nat} {x : Word} (h : Spares [r] [q] m m') (part : Part u r)
    (apart : Apart u q) (inner : Part (x, n) u) : readLE m' x n = readLE m x n :=
  read_agree fun y hit => h r (.head _) y (part y (inner y hit)) (outside_iff.mpr
    fun s mem other => by
      obtain rfl := List.mem_singleton.mp mem
      exact apart y (inner y hit) other)

end BtcLean.Impl.ISA.Symbolic

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open Wide

/-- A fact about the current memory joins the hypotheses. -/
theorem leads_note {G : Program} {pc : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
    (claim : Memory → Prop) (h : claim m) (next : claim m → Leads G.p G.lib ⟨pc, r, m⟩ post) :
    Leads G.p G.lib ⟨pc, r, m⟩ post := next h

end BtcLean.Impl.ISA.RV64.Go
