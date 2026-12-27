import BtcLean.Impl.ISA.RV64.SigCacheAddRun
import BtcLean.Impl.ISA.RV64.SigCacheAllowed
import BtcLean.Impl.ISA.RV64.SigCacheExistsRun
import BtcLean.Impl.ISA.RV64.SigCacheMade

/-!
  # A signature cache from NewSigCache meets its contracts on RV64

  The proofs of CheckSignature and of the engine use contracts for Exists and
  Add. Both methods run from their linked code, so only the lock, the map and
  the atomic addition of the Go runtime remain as contracts.

  Checked claims:
  * A cache from NewSigCache meets the contracts for Exists and Add.
  * An engine may hold such a cache.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages

variable {p : Permissions} {lib : Library} {H : GoHeap} {d fee : Nat} {I : Word → Prop}
  {start : Memory} {sc M : Word}

/-- Exists finds only checks that pass. -/
theorem Made.finds (h : Made p lib H d fee I start sc M) :
    Finds p lib H (264 + d) (6 * fee) I start sc :=
  fun _ _ _ _ enter at_ size value sig key room =>
    (Exists.run h.tools h.object h.existsCode h.vector (by omega) enter at_ size value sig key
      (by omega)).bind fun _ ⟨back, valid, effect⟩ =>
        .done ⟨back, valid, effect.weaken (by omega)⟩

/-- Add returns if it gets a check that passes. -/
theorem Made.adds (h : Made p lib H d fee I start sc M) :
    Adds p lib H (264 + d) (6 * fee) I start sc :=
  fun _ _ _ _ enter at_ size value sig key valid room =>
    Add.run h.tools h.object h.addCode h.barrier le_rfl enter at_ size value sig key valid room

/-- The cache meets all contracts that CheckSignature needs. -/
theorem Made.cache (h : Made p lib H d fee I start sc M) :
    Cache p lib H (264 + d) (6 * fee) I start sc where
  check := h.check
  existsCode := h.existsCode _ (.head _)
  addCode := h.addCode _ (.head _)
  finds := h.finds
  adds := h.adds

/-- An engine may hold a cache from NewSigCache, and it may hold none. -/
theorem Made.allowed (move : sc ≠ 0 → MoveCode p I start)
    (h : sc ≠ 0 → ∃ M, Made p lib H d fee I start sc M) :
    Allowed p (Held p lib H (264 + d) (6 * fee)) I start sc where
  move := move
  lasts J heap sub same := by
    by_cases none : sc = 0
    · exact .inl none
    obtain ⟨M, made⟩ := h none
    exact .inr ⟨none, (made.now sub same).cache⟩

end BtcLean.Impl.ISA.RV64.SigCache
