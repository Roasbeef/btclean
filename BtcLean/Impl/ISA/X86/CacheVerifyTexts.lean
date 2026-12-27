import BtcLean.Impl.ISA.SignatureCacheImages
import BtcLean.Impl.ISA.X86.HasherEnv

/-!
  # The code of Core's caching verifiers on x86-64

  A verifier calls the function that computes the entry of the signature,
  which hashes, and the lookup in the cache.

  Checked claim:
  * The code survives writes to writable ranges.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service)
open Eval.WitnessHash (codeAway)
open Hasher (Routine)

/-- The code of a verifier, of the function that computes its entry, of the
hash services and of the lookup. -/
structure Texts (R E : Routine) (p : Permissions) (m : Memory) : Prop where
  /-- The verifier. -/
  verifier : Mapped R.base R.code m ∧ UserSpan p.executable R.base R.code.size
  /-- The function that computes the entry. -/
  entry : Mapped E.base E.code m ∧ UserSpan p.executable E.base E.code.size
  /-- The services that hash. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ UserSpan p.executable k.base k.code.size
  /-- The lookup. -/
  lookup : Mapped EvalImages.coreAMD64SignatureCacheGetBase EvalImages.coreAMD64SignatureCacheGet
      m ∧ UserSpan p.executable EvalImages.coreAMD64SignatureCacheGetBase
    EvalImages.coreAMD64SignatureCacheGet.size

variable {p : Permissions} {R E : Routine} {m heap : Memory} {rs : List (Word × Nat)}

/-- The code survives writes to writable ranges. -/
theorem Texts.after (h : Texts R E p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : Texts R E p heap := by
  have next {b : Word} {code : Array (BitVec 8)}
      (h : Mapped b code m ∧ UserSpan p.executable b code.size) :
      Mapped b code heap ∧ UserSpan p.executable b code.size :=
    ⟨keep.mapped (fun r mem => codeAway (own r mem) h.2) h.1, h.2⟩
  exact ⟨next h.verifier, next h.entry, fun k => next (h.services k), next h.lookup⟩

end BtcLean.Impl.ISA.X86.CacheVerify
