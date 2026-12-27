import BtcLean.Impl.ISA.RV64.CoreAssumed
import BtcLean.Impl.ISA.RV64.CoreScriptHashOutside
import BtcLean.Impl.ISA.RV64.CoreSha256.Services
import BtcLean.Impl.ISA.RV64.CoreShortHash.Services
import BtcLean.Impl.ISA.RV64.CoreThrowSpendLibrary

/-!
  # Core's spend proofs with the linked hash functions on RV64

  The proofs about VerifyScript hold for every library with the contracts of
  the outside functions, SHA-256, SHA-1 and RIPEMD-160 included. The code of
  the hash functions meets their contracts, so a run needs no contract for
  them.

  Checked claims:
  * `Assumed.hashed`: if a run succeeds with every library that has all
    contracts, it succeeds on the wide machine with the linked hash functions
    and the contracts of `Assumed`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (State DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data heapLibrary secpLibrary throwLibrary)
open CoreShortHash (Program)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib base : Library}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {post : State → Prop} {s : State} {cell : BitVec 64} {seat : Core.CacheSeat}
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

/-- `memcpy` and `memset` have the contract that the callers of SHA-256
use. -/
private theorem plain (bytes : base.Covers (Chain.byteLibrary p)) :
    base.Covers ((CoreSha.library p).only fun s => ¬hashing s) := by
  rintro s ⟨⟨k, entry, needs⟩, out⟩
  have entry' : CoreSpend.AbiEntry p 4096 s := ⟨entry.aligned, entry.link, entry.scratch⟩
  have other (j : CoreSha.Service) (at_ : s.pc = j.base) : j = k :=
    CoreSha.Service.base_inj (at_.symm.trans entry.pc)
  cases k with
  | copy =>
    obtain ⟨write, below, read, gap, below'⟩ := needs
    obtain ⟨ready, answer, allowed⟩ := bytes s
      ⟨entry', .inl ⟨entry.pc, ⟨read, write, below', below⟩, gap⟩⟩
    refine ⟨ready, answer, fun t reply => ?_⟩
    obtain ⟨back, copied, -⟩ := allowed t reply
    obtain ⟨changes, same, result⟩ := copied entry.pc
    refine ⟨back, fun j at_ => ?_⟩
    obtain rfl := other j at_
    refine ⟨changes.mono (by simp [CoreSpend.heapScratch, CoreSha.Service.writes]), ?_, result⟩
    simp only [ShaReply.argument]
    exact List.ofFn_inj.mpr (funext fun j => congrArg UInt8.ofBitVec (same j j.isLt))
  | fill =>
    obtain ⟨write, below⟩ := needs
    obtain ⟨ready, answer, allowed⟩ := bytes s ⟨entry', .inr ⟨entry.pc, write, below⟩⟩
    refine ⟨ready, answer, fun t reply => ?_⟩
    obtain ⟨back, -, filled⟩ := allowed t reply
    obtain ⟨changes, same, result⟩ := filled entry.pc
    refine ⟨back, fun j at_ => ?_⟩
    obtain rfl := other j at_
    refine ⟨changes.mono (by simp [CoreSpend.heapScratch, CoreSha.Service.writes]), ?_, result⟩
    refine List.ext_getElem (by simp [ShaReply.argument]) fun j one two => ?_
    simp only [ShaReply.argument, List.length_ofFn] at one
    simp only [ShaReply.argument, List.getElem_ofFn, List.getElem_replicate, same j one]
  | _ => exact absurd (show s.pc ∈ CoreSha256.entries from entry.pc ▸ by decide) out

/-- The functions that hash or copy have their contract. -/
theorem withHashes_sha (bytes : base.Covers (Chain.byteLibrary p)) :
    (withHashes p base).Covers (CoreSha.library p) := by
  refine Library.patch_own (fun _ => CoreSha.library_replies)
    (Library.patch_base (plain bytes) ?_)
  rintro s ⟨⟨k, entry, -⟩, -⟩ in_
  rw [shortening, entry.pc] at in_
  revert in_
  cases k <;> decide

/-- So do SHA-1 and RIPEMD-160. -/
theorem withHashes_short : (withHashes p base).Covers (CoreShortHash.library p) := by
  refine Library.patch_base (Library.patch_own (fun _ => CoreShortHash.library_replies) ?_) ?_
  · rintro s ⟨⟨k, h, at_, -⟩, out⟩
    refine absurd (show s.pc ∈ CoreShortHash.entries from ?_) out
    rw [at_]
    cases k <;> cases h <;> decide
  · rintro s ⟨k, h, at_, -⟩ in_
    rw [hashing, at_] at in_
    revert in_
    cases k <;> cases h <;> decide

/-- The library with the contracts of the hash functions has all contracts. -/
theorem Assumed.withHashes (h : Assumed p H F base encode pair seat known) :
    (withHashes p base).Covers (throwLibrary H F) ∧
      Outside p H (CoreScriptHash.withHashes p base) encode pair ∧
      (CoreScriptHash.withHashes p base).Covers (XOnly.library p encode) ∧
      (CoreScriptHash.withHashes p base).Covers (CacheGet.lookups p seat known) := by
  refine ⟨withHashes_kept h.raise ?_, ⟨withHashes_kept h.heap ?_, withHashes_sha h.bytes,
    withHashes_kept h.secp ?_, withHashes_short, withHashes_kept h.compare ?_,
    withHashes_kept h.guards ?_⟩, withHashes_kept h.keys ?_, withHashes_kept h.lookup ?_⟩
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
  · exact fun s ready => ready.1 ▸ by decide
  · rintro s ⟨k, entry, -⟩
    rw [entry.pc]
    cases k <;> decide
  · exact fun s ready => CacheGet.lookups_entry ready ▸ by decide

/-- If each reply of the other functions changes only writable bytes, then so does each reply of
this library. -/
theorem withHashes_contained (small : Contained p base) : Contained p (withHashes p base) :=
  sha_contained.patch (short_contained.patch small)

/-- The linked code of the hash functions gives the replies of this library. -/
theorem withHashes_code (prog : ∀ g, Program g p cell s.mem)
    (helpers : base.Covers (CoreSha256.helpers p)) (small : Contained p base)
    (live : ∀ t, base.ready t → ∃ u, base.reply t u) (ready : (withHashes p base).ready s) :
    Leads p base s ((withHashes p base).reply s) := by
  rcases ready with ⟨in_, ready⟩ | ⟨out, ⟨in_, ready⟩ | ⟨out', ready⟩⟩
  · exact (CoreSha256.leads_service (prog .sha1).common helpers small ready in_).mono
      fun u reply => ⟨fun _ => reply, fun out => absurd in_ out⟩
  · exact (CoreShortHash.leads_service prog helpers small ready).mono
      fun u reply => ⟨fun one => absurd one out, fun _ => ⟨fun _ => reply, fun no => absurd in_ no⟩⟩
  · exact .call ready (live _ ready) fun u reply =>
      .done ⟨fun in_ => absurd in_ out, fun _ => ⟨fun in_ => absurd in_ out', fun _ => reply⟩⟩

/-- Replace the contracts of the hash functions by the linked code. -/
theorem Assumed.hashed (h : Assumed p H F lib encode pair seat known)
    (prog : ∀ g, Program g p cell s.mem)
    (run : ∀ full : Library, full.Covers (throwLibrary H F) → Outside p H full encode pair →
      full.Covers (XOnly.library p encode) → full.Covers (CacheGet.lookups p seat known) →
      RV64.Served p full post s) :
    Leads p lib s post := by
  have small := h.narrow
  obtain ⟨raise, functions, keys, lookup⟩ := small.withHashes
  exact Served.widen (Leads.implement (Leads.of (run _ raise functions keys lookup))
    (withHashes_contained h.contained) fun _ ready same =>
      withHashes_code (fun g => (prog g).frozen same) small.helpers h.contained
        (fun _ one => h.live one) ready) h.widen

end BtcLean.Impl.ISA.RV64.CoreScriptHash
