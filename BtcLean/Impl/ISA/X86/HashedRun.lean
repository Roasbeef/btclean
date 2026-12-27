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
theorem withHashes_kept {part : Library} (cover : base.Covers part)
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

/-- The functions that hash have their contract. -/
theorem withHashes_sha : (withHashes p base).Covers (CoreSha.library p) :=
  Library.patch_own (fun _ => CoreSha.library_replies)
    fun _ both => absurd (sha_entry both.1) both.2

/-- So do SHA-1 and RIPEMD-160. -/
theorem withHashes_short : (withHashes p base).Covers (CoreShortHash.library p) :=
  Library.patch_base (Library.patch_own (fun _ => CoreShortHash.library_replies)
    fun _ both => absurd (short_entry both.1).1 both.2) fun _ ready => (short_entry ready).2

/-- The library with the contracts of the hash functions has all contracts. -/
theorem Assumed.withHashes (h : Assumed p H F base encode pair seat known) :
    (withHashes p base).Covers (throwLibrary H F) ∧
      Outside p H (ScriptHash.withHashes p base) encode pair ∧
      (ScriptHash.withHashes p base).Covers (XOnly.library p encode) ∧
      (ScriptHash.withHashes p base).Covers (CacheGet.lookups p seat known) := by
  refine ⟨withHashes_kept h.raise ?_, ⟨withHashes_kept h.heap ?_, withHashes_sha,
    withHashes_kept h.secp ?_, withHashes_short, withHashes_kept h.compare ?_⟩,
    withHashes_kept h.keys ?_, withHashes_kept h.lookup ?_⟩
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

/-- If each reply of the other functions changes only writable bytes, then so does each reply of
this library. -/
theorem withHashes_contained (small : Contained p base) : Contained p (withHashes p base) :=
  sha_contained.patch (short_contained.patch small)

/-- If they keep the thread base, then so does this library. -/
theorem withHashes_steady (small : Steady base) : Steady (withHashes p base) :=
  steady_patch sha_steady (steady_patch short_steady small)

/-- The linked code of the hash functions gives the replies of this library. -/
theorem withHashes_code (long : CoreSha256.Program p s.fsBase s.mem)
    (short : ∀ g, CoreShortHash.Program g p s.fsBase s.mem)
    (helpers : base.Covers (CoreSha256.helpers p)) (small : Contained p base)
    (live : ∀ t, base.ready t → ∃ u, base.reply t u) (ready : (withHashes p base).ready s) :
    Leads p base s ((withHashes p base).reply s) := by
  rcases ready with ⟨in_, ready⟩ | ⟨out, ⟨in_, ready⟩ | ⟨out', ready⟩⟩
  · exact (CoreSha256.leads_service long helpers small ready).mono
      fun u reply => ⟨fun _ => reply, fun out => absurd in_ out⟩
  · exact (CoreShortHash.leads_service short small ready).mono
      fun u reply => ⟨fun one => absurd one out, fun _ => ⟨fun _ => reply, fun no => absurd in_ no⟩⟩
  · exact .call ready (live _ ready) fun u reply =>
      .done ⟨fun in_ => absurd in_ out, fun _ => ⟨fun in_ => absurd in_ out', fun _ => reply⟩⟩

/-- Replace the contracts of the hash functions by the linked code. -/
theorem Assumed.hashed (h : Assumed p H F lib encode pair seat known)
    (long : CoreSha256.Program p s.fsBase s.mem)
    (short : ∀ g, CoreShortHash.Program g p s.fsBase s.mem)
    (run : ∀ full : Library, full.Covers (throwLibrary H F) → Outside p H full encode pair →
      full.Covers (XOnly.library p encode) → full.Covers (CacheGet.lookups p seat known) →
      Served p full post s) :
    Leads p lib s post := by
  have small := h.narrow
  obtain ⟨raise, functions, keys, lookup⟩ := small.withHashes
  exact Served.widen (Leads.implement (Leads.of (run _ raise functions keys lookup))
    (withHashes_contained h.contained) (withHashes_steady h.steady) fun t ready same tls =>
      withHashes_code (tls ▸ long.frozen same) (fun g => tls ▸ (short g).frozen same) small.helpers
        h.contained (fun _ one => h.live one) ready) h.widen

end BtcLean.Impl.ISA.X86.ScriptHash
