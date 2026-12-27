import BtcLean.Impl.ISA.RV64.Chain.Go.CoinState

/-!
  # More loaded objects

  The functions of a reorganization load blocks and spent coins one after the other. The
  objects that are already there stay.

  Checked claims:
  * `MoreLoaded.refl`, `MoreLoaded.trans`: the relation is a preorder.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- The state `c'` has the best chain of `c` and all loaded objects of `c`. -/
structure MoreLoaded (c c' : CoinState) : Prop where
  /-- The best chain. -/
  chain : c'.chain = c.chain
  /-- The database. -/
  stored : c'.stored = c.stored
  /-- The coin cache fits to the best chain. -/
  ahead : c'.ahead = c.ahead
  /-- The blocks. -/
  blocks : ∀ x B n, c.blocks x B n → c'.blocks x B n
  /-- The spent coins. -/
  spent : ∀ x B, c.spent x B → c'.spent x B

variable {c c' c'' : CoinState}

/-- Nothing has changed. -/
theorem MoreLoaded.refl : MoreLoaded c c := ⟨rfl, rfl, rfl, fun _ _ _ => id, fun _ _ => id⟩

/-- Two stretches of a function. -/
theorem MoreLoaded.trans (h : MoreLoaded c c') (h' : MoreLoaded c' c'') : MoreLoaded c c'' :=
  ⟨h'.chain.trans h.chain, h'.stored.trans h.stored, h'.ahead.trans h.ahead,
    fun x B n one => h'.blocks x B n (h.blocks x B n one),
    fun x B one => h'.spent x B (h.spent x B one)⟩

end BtcLean.Impl.ISA.RV64.Chain
