import BtcLean.Impl.ISA.RV64.CacheGet

/-!
  # The lookups of a checker with or without a signature cache on RV64

  A checker without a cache makes no lookup, so it needs no contract.
-/

namespace BtcLean.Impl.ISA.RV64.CacheGet

open BtcLean.Impl.Btcd.RiscV (State)
open Core (CacheSeat)

/-- The contract for the lookups in the cache at `seat` if the checker has one. -/
def lookups (p : Permissions) (seat : CacheSeat) : Option (List UInt8 → Bool) → Library
  | none => ⟨fun _ => False, fun _ _ => False⟩
  | some known => library p seat known

/-- Every admitted lookup has a reply. -/
theorem lookups_replies {p : Permissions} {seat : CacheSeat} {known : Option (List UInt8 → Bool)}
    {s : State} (ready : (lookups p seat known).ready s) :
    ∃ t, (lookups p seat known).reply s t := by
  cases known with
  | none => exact ready.elim
  | some known => exact library_replies ready

/-- A lookup starts at the entry of `SignatureCache::Get`. -/
theorem lookups_entry {p : Permissions} {seat : CacheSeat} {known : Option (List UInt8 → Bool)}
    {s : State} (ready : (lookups p seat known).ready s) :
    s.pc = EvalImages.coreRV64SignatureCacheGetBase := by
  cases known with
  | none => exact ready.elim
  | some known => exact ready.pc

end BtcLean.Impl.ISA.RV64.CacheGet
