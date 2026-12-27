import BtcLean.Impl.ISA.X86.CacheGet

/-!
  # The lookups of a checker with or without a signature cache on x86-64

  Checked claims:
  * Every admitted lookup has a reply.
-/

namespace BtcLean.Impl.ISA.X86.CacheGet

open BtcLean.Impl.ISA.RV64 (Permissions)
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
    s.pc = EvalImages.coreAMD64SignatureCacheGetBase := by
  cases known with
  | none => exact ready.elim
  | some known => exact ready.pc

end BtcLean.Impl.ISA.X86.CacheGet
