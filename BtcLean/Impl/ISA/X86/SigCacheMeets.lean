import BtcLean.Impl.ISA.X86.SigCacheAddRun
import BtcLean.Impl.ISA.X86.SigCacheExistsRun
import BtcLean.Impl.ISA.X86.SigCacheMade
import BtcLean.Impl.ISA.X86.SigCacheWitness

/-!
  # A signature cache from NewSigCache meets its contracts on x86-64

  The proofs of CheckSignature and of the engine use contracts for Exists and
  Add. Both methods run from their linked code, so only the lock, the map, the
  comparison of bytes and the atomic addition of the Go runtime remain as
  contracts.

  Checked claims:
  * A cache from NewSigCache meets the contracts for Exists and Add.
  * A caller may pass such a cache, or none, to the engine.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

variable {p : Permissions} {lib : Library} {H : GoHeap} {d fee : Nat} {I : Word → Prop}
  {start : Memory} {sc M : Word}

/-- Exists finds only checks that pass. -/
theorem Made.finds (h : Made p lib H d fee I start sc M) :
    Finds p lib H (280 + d) (6 * fee) I start sc :=
  fun _ _ _ _ enter at_ size value sig key room =>
    (Exists.run h.tools h.object h.existsCode h.compares h.user (by omega) enter at_ size value
      sig key (by omega)).bind fun _ ⟨back, valid, effect⟩ =>
        .done ⟨back, valid, effect.weaken (by omega)⟩

/-- Add returns if it gets a check that passes. -/
theorem Made.adds (h : Made p lib H d fee I start sc M) :
    Adds p lib H (280 + d) (6 * fee) I start sc :=
  fun _ _ _ _ enter at_ size value sig key valid room =>
    Add.run h.tools h.object h.addCode h.user h.barrier le_rfl enter at_ size value sig key valid
      room

/-- The cache meets all contracts that CheckSignature needs. -/
theorem Made.cache (h : Made p lib H d fee I start sc M) :
    Cache p lib H (280 + d) (6 * fee) I start sc where
  check := h.check
  existsCode := h.existsCode _ (.head _)
  addCode := h.addCode _ (.head _)
  finds := h.finds
  adds := h.adds

/-- A caller may pass a cache from NewSigCache, or none: its code is linked, and
in every memory that keeps the inputs its Exists finds only checks that pass and
its Add returns. -/
theorem Made.given (h : sc ≠ 0 → ∃ M, Made p lib H d fee I start sc M) :
    NewEngine.CacheGiven p lib H (280 + d) (6 * fee) I start sc := fun nonzero => by
  obtain ⟨M, made⟩ := h nonzero
  exact ⟨made.check, made.existsCode _ (.head _), made.addCode _ (.head _),
    fun K heap sub same => ⟨(made.now sub same).finds, (made.now sub same).adds⟩⟩

end BtcLean.Impl.ISA.X86.SigCache
