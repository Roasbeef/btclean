import BtcLean.Impl.ISA.RV64.HasherEnv
import BtcLean.Impl.ISA.SignatureCacheImages

/-!
  # The code of Core's caching verifiers on RV64

  A verifier calls the function that computes the entry of the signature,
  which hashes, and the lookup in the cache.

  Checked claim:
  * The code survives writes to writable ranges.
-/

namespace BtcLean.Impl.ISA.RV64.CacheVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open CoreSha (Service)
open Hasher (Routine)

/-- The code of a verifier, of the function that computes its entry, of the
hash services and of the lookup. -/
structure Texts (R E : Routine) (p : Permissions) (m : Memory) : Prop where
  /-- The verifier. -/
  verifier : Mapped R.base R.code m ∧ TextAccess p R.base R.code.size
  /-- The function that computes the entry. -/
  entry : Mapped E.base E.code m ∧ TextAccess p E.base E.code.size
  /-- The services that hash. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size
  /-- The lookup. -/
  lookup : Mapped EvalImages.coreRV64SignatureCacheGetBase EvalImages.coreRV64SignatureCacheGet m ∧
    TextAccess p EvalImages.coreRV64SignatureCacheGetBase EvalImages.coreRV64SignatureCacheGet.size

variable {p : Permissions} {R E : Routine} {m heap : Memory} {rs : List (Word × Nat)}

/-- The code survives writes to writable ranges. -/
theorem Texts.after (h : Texts R E p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Texts R E p heap := by
  have apart {b : Word} {k : Nat} (ex : Span p.executable b k) : Clear rs b k :=
    fun r mem => Eval.WitnessHash.codeAway (own r mem) ex
  exact ⟨⟨keep.mapped (apart h.verifier.2.2) h.verifier.1, h.verifier.2⟩,
    ⟨keep.mapped (apart h.entry.2.2) h.entry.1, h.entry.2⟩,
    fun k => ⟨keep.mapped (apart (h.services k).2.2) (h.services k).1, (h.services k).2⟩,
    ⟨keep.mapped (apart h.lookup.2.2) h.lookup.1, h.lookup.2⟩⟩

end BtcLean.Impl.ISA.RV64.CacheVerify
