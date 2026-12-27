import BtcLean.Impl.ISA.X86.CoreSha256.Services
import BtcLean.Impl.ISA.X86.CoreShortHash.Services
import BtcLean.Impl.ISA.X86.HashedAssumed
import BtcLean.Impl.ISA.X86.ScriptHashOutside

/-!
  # Core's spend proofs with the linked hash functions on x86-64

  The proofs about VerifyScript hold for every library with the contracts of
  the outside functions, SHA-256, SHA-1 and RIPEMD-160 included. The code of
  the hash functions meets their contracts, so a run needs no contract for
  them.

  Checked claims:
  * `Assumed.hashed`: if a run succeeds with every library that has all
    contracts, it succeeds on the wide machine with the linked hash functions
    and the contracts of `Assumed`.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Secp256k1 (Point)
open Wide (Contained Leads steady_patch)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib base : Library}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {post : State → Prop} {s : State} {seat : Core.CacheSeat}
  {known : Option (List UInt8 → Bool)}

/-- A call of a SHA-256 function. -/
def hashing (s : State) : Prop := s.pc ∈ CoreSha256.entries

/-- A call of a SHA-1 or RIPEMD-160 function. -/
def shortening (s : State) : Prop := s.pc ∈ CoreShortHash.entries

/-- The library with the contracts of the hash functions for their calls. -/
def withHashes (p : Permissions) (base : Library) : Library :=
  Library.patch hashing (CoreSha.library p)
    (Library.patch shortening (CoreShortHash.library p) base)

/-- Contracts about other functions stay as they are. -/
private theorem kept {part : Library} (cover : base.Covers part)
    (away : ∀ s, part.ready s → s.pc ∉ CoreSha256.entries ++ CoreShortHash.entries) :
    (withHashes p base).Covers part :=
  Library.patch_base (Library.patch_base cover fun s ready in_ =>
    away s ready (List.mem_append_right _ in_)) fun s ready in_ =>
      away s ready (List.mem_append_left _ in_)

private theorem sha_entry (ready : (CoreSha.library p).ready s) : hashing s := by
  obtain ⟨k, entry, -⟩ := ready
  rw [hashing, entry.pc]
  cases k <;> decide

private theorem short_entry (ready : (CoreShortHash.library p).ready s) :
    shortening s ∧ ¬hashing s := by
  obtain ⟨k, h, at_, -⟩ := ready
  rw [shortening, hashing, at_]
  cases k <;> cases h <;> decide

/-- The library with the contracts of the hash functions has all contracts. -/
theorem Assumed.withHashes (h : Assumed p H F base encode pair seat known) :
    (withHashes p base).Covers (throwLibrary H F) ∧
      Outside p H (ScriptHash.withHashes p base) encode pair ∧
      (ScriptHash.withHashes p base).Covers (XOnly.library p encode) ∧
      (ScriptHash.withHashes p base).Covers (CacheGet.lookups p seat known) := by
  refine ⟨kept h.raise ?_, ⟨kept h.heap ?_, Library.patch_own (fun _ => CoreSha.library_replies)
    fun s both => absurd (sha_entry both.1) both.2, kept h.secp ?_,
    Library.patch_base (Library.patch_own (fun _ => CoreShortHash.library_replies)
      fun s both => absurd (short_entry both.1).1 both.2) fun s ready => (short_entry ready).2,
    kept h.compare ?_⟩, kept h.keys ?_, kept h.lookup ?_⟩
  · rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  · rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  · rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  · exact fun s ready => ready.1 ▸ by decide
  · rintro s ⟨k, at_, -⟩
    rw [at_]
    cases k <;> decide
  · exact fun s ready => CacheGet.lookups_entry ready ▸ by decide

/-- Replace the contracts of the hash functions by the linked code. -/
theorem Assumed.hashed (h : Assumed p H F lib encode pair seat known)
    (long : CoreSha256.Program p s.fsBase s.mem)
    (short : ∀ g, CoreShortHash.Program g p s.fsBase s.mem)
    (run : ∀ full : Library, full.Covers (throwLibrary H F) → Outside p H full encode pair →
      full.Covers (XOnly.library p encode) → full.Covers (CacheGet.lookups p seat known) →
      Served p full post s) :
    Leads p lib s post := by
  have small := h.narrow
  have contained := h.contained
  obtain ⟨raise, functions, keys, lookup⟩ := small.withHashes
  refine Served.widen (Leads.implement (Leads.of (run _ raise functions keys lookup))
    (sha_contained.patch (short_contained.patch contained))
    (steady_patch sha_steady (steady_patch short_steady h.steady)) fun t ready same tls => ?_)
    h.widen
  have long : CoreSha256.Program p t.fsBase t.mem := tls ▸ long.frozen same
  have short (g) : CoreShortHash.Program g p t.fsBase t.mem := tls ▸ (short g).frozen same
  rcases ready with ⟨in_, ready⟩ | ⟨out, ⟨in_, ready⟩ | ⟨out', ready⟩⟩
  · exact (CoreSha256.leads_service long small.helpers contained ready).mono
      fun u reply => ⟨fun _ => reply, fun out => absurd in_ out⟩
  · exact (CoreShortHash.leads_service short contained ready).mono
      fun u reply => ⟨fun one => absurd one out, fun _ => ⟨fun _ => reply, fun no => absurd in_ no⟩⟩
  · exact .call ready (h.live ready) fun u reply =>
      .done ⟨fun in_ => absurd in_ out, fun _ => ⟨fun in_ => absurd in_ out', fun _ => reply⟩⟩

end BtcLean.Impl.ISA.X86.ScriptHash
