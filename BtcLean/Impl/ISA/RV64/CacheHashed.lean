import BtcLean.Impl.ISA.RV64.CacheOutside
import BtcLean.Impl.ISA.RV64.CoreHashedRun
import BtcLean.Impl.ISA.RV64.HashesBehind

/-!
  # The linked signature cache with the linked hash functions on RV64

  A spend proof with the code of the signature cache assumes contracts for the
  functions that VerifyScript calls and for the ones that the cache calls. Both
  include the hash functions. Their linked code works on the memory with the
  table and calls the same outside functions.

  Some conclusions are about the states that a run goes through. So a reply that
  the proof uses is always a state that the code of the hash function reaches.

  Checked claims:
  * `CacheAssumed.hashed`: if a run succeeds with every library that has all
    contracts and gives only states of the real run, then the real run succeeds
    with the linked hash functions.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core (CacheImports CacheTable)
open BtcLean.Script (SignatureCache)
open CacheTables (Serves)
open CoreSpend (Other asked)
open CoreShortHash (Program)
open Wide

variable {q p : Permissions} {outer base lib low part : Library} {T : CacheTable}
  {I : CacheImports} {blank m : Memory} {post : State → Prop} {s t : State} {cell : Word}
  {rs : List (Word × Nat)}

/-- The hashed bytes of an earlier signature in the log, or of a signature that the real run from
`s` checks. -/
def Passed (p : Permissions) (lib : Library) (cache : SignatureCache) (log : List (List UInt8))
    (s : State) (input : List UInt8) : Prop :=
  input ∈ log ∨ ∃ t, Visits (Step p) lib s t ∧ asked cache t = some input

/-- The contracts of the functions without proved code that the code of the cache and the hash
functions call. They are about the memory with the table. -/
structure CacheAssumed (p : Permissions) (T : CacheTable) (I : CacheImports) (lib : Library) :
    Prop where
  /-- `memcpy` and `memset`. -/
  bytes : lib.Covers (Chain.byteLibrary p)
  /-- `memcpy` with little stack and the byte swaps. -/
  helpers : lib.Covers (CoreSha256.helpers p)
  /-- `memcmp`. -/
  compare : lib.Covers (Compare.library p)
  /-- The lock functions. -/
  locks : lib.Covers (CacheLock.library p T I)
  /-- The atomic operations. -/
  marks : lib.Covers (AtomicByte.library p)

/-- A contract of a contract. -/
private theorem covers_trans (one : lib.Covers low) (two : low.Covers part) : lib.Covers part :=
  fun s ready =>
    have ⟨admitted, _, allowed⟩ := two s ready
    have ⟨yes, live, stronger⟩ := one s admitted
    ⟨yes, live, fun t reply => allowed t (stronger t reply)⟩

/-- A library with stronger contracts also answers the caller. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Behind.covers (behind : Behind q rs blank outer low)
    (cover : lib.Covers low) : Behind q rs blank outer lib := fun s ready =>
  have ⟨admitted, _, allowed⟩ := behind s ready
  have ⟨yes, live, stronger⟩ := cover s admitted
  ⟨yes, live, fun t reply => allowed t (stronger t reply)⟩

/-- Two libraries that share the calls by the program counter. -/
theorem behind_patch {own own' : Library} {here : State → Prop}
    (seen : ∀ s, here (hidden rs blank s) ↔ here s) (one : Behind q rs blank own own')
    (two : Behind q rs blank outer base) :
    Behind q rs blank (Library.patch here own outer) (Library.patch here own' base) := by
  rintro s (⟨in_, ready⟩ | ⟨out, ready⟩)
  · have in_ := (seen s).mp in_
    obtain ⟨admitted, ⟨t, reply⟩, allowed⟩ := one s ready
    refine ⟨.inl ⟨in_, admitted⟩, ⟨t, fun _ => reply, fun out => absurd in_ out⟩, fun t both => ?_⟩
    have ⟨reply, kept⟩ := allowed t (both.1 in_)
    exact ⟨⟨fun _ => reply, fun out => absurd ((seen s).mpr in_) out⟩, kept⟩
  · have out := fun in_ => out ((seen s).mpr in_)
    obtain ⟨admitted, ⟨t, reply⟩, allowed⟩ := two s ready
    refine ⟨.inr ⟨out, admitted⟩, ⟨t, fun in_ => absurd in_ out, fun _ => reply⟩, fun t both => ?_⟩
    have ⟨reply, kept⟩ := allowed t (both.2 out)
    exact ⟨⟨fun in_ => absurd ((seen s).mp in_) out, fun _ => reply⟩, kept⟩

/-- With the hash functions the library on the whole memory still answers the callers. -/
theorem withHashes_behind (blind : q.Blind rs) (le : q.Within p)
    (behind : Behind q rs blank outer base) :
    Behind q rs blank (withHashes q outer) (withHashes p base) :=
  behind_patch (fun _ => .rfl) (CoreSha.behind blind le)
    (behind_patch (fun _ => .rfl) (CoreShortHash.behind blind le) behind)

/-- No hash function starts at the entry of a caching verifier. -/
theorem withHashes_other (other : Other outer) : Other (withHashes q outer) := by
  have apart : CacheVerifyEcdsa.here ∉ CoreSha256.entries ++ CoreShortHash.entries ∧
      CacheVerifySchnorr.here ∉ CoreSha256.entries ++ CoreShortHash.entries := by decide
  rintro s (⟨in_, -⟩ | ⟨-, ⟨in_, -⟩ | ⟨-, ready⟩⟩)
  · exact ⟨fun at_ => apart.1 (List.mem_append_left _ (at_ ▸ in_)),
      fun at_ => apart.2 (List.mem_append_left _ (at_ ▸ in_))⟩
  · exact ⟨fun at_ => apart.1 (List.mem_append_right _ (at_ ▸ in_)),
      fun at_ => apart.2 (List.mem_append_right _ (at_ ▸ in_))⟩
  · exact other s ready

/-- With the hash functions the library has all functions that the cache calls. -/
theorem CacheAssumed.serves (h : CacheAssumed p T I base) (apart : Imported I) :
    Serves (withHashes p base) p T I := by
  have sha : ∀ a ∈ CoreSha256.entries, a ∈ [CoreSha.Service.construct, .write, .finalize, .reset,
      .count, .output, .copy, .fill].map CoreSha.Service.base := by
    intro a mem
    simp only [CoreSha256.entries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact List.mem_map_of_mem (by simp)
  have sub : ∀ a ∈ CoreSha256.entries ++ CoreShortHash.entries, a ∈ callerEntries := by
    intro a mem
    simp only [callerEntries, List.mem_append]
    exact (List.mem_append.mp mem).elim
      (fun one => .inl (.inl (.inl (.inl (.inl (.inr (sha a one)))))))
      fun two => .inl (.inl (.inl (.inr two)))
  refine ⟨withHashes_sha h.bytes, withHashes_kept h.compare fun s ready => ?_,
    withHashes_kept h.locks fun s ready in_ => ?_, withHashes_kept h.marks ?_⟩
  · rw [ready.pc]
    decide
  · rcases ready.pc with at_ | at_ | at_ <;> rw [at_] at in_ <;>
      exact (apart _ (by simp)).1 (sub _ in_)
  · intro s ready
    obtain ⟨k, one, at_, -⟩ := ready.entry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl <;> rw [at_] <;> decide

/-- The calls that the callers make or that one of these contracts admits. -/
private def Called (p : Permissions) (rs : List (Word × Nat)) (blank : Memory) (T : CacheTable)
    (I : CacheImports) (outer : Library) (s : State) : Prop :=
  outer.ready (hidden rs blank s) ∨ (Chain.byteLibrary p).ready s ∨ (CoreSha256.helpers p).ready s ∨
    (Compare.library p).ready s ∨ (CacheLock.library p T I).ready s ∨ (AtomicByte.library p).ready s

/-- The part of the library for these calls. -/
private theorem CacheAssumed.narrow (h : CacheAssumed p T I base) :
    CacheAssumed p T I (base.only (Called p rs blank T I outer)) where
  bytes := h.bytes.only fun _ ready => .inr (.inl ready)
  helpers := h.helpers.only fun _ ready => .inr (.inr (.inl ready))
  compare := h.compare.only fun _ ready => .inr (.inr (.inr (.inl ready)))
  locks := h.locks.only fun _ ready => .inr (.inr (.inr (.inr (.inl ready))))
  marks := h.marks.only fun _ ready => .inr (.inr (.inr (.inr (.inr ready))))

/-- Such a call has a reply, and each reply changes only writable bytes. -/
private theorem CacheAssumed.answered (h : CacheAssumed p T I base) (le : q.Within p)
    (behind : Behind q rs blank outer base) (call : Called p rs blank T I outer s) :
    (∃ t, base.reply s t) ∧ ∀ t, base.reply s t → Frozen p s.mem t.mem := by
  have go {part : Library} (cover : base.Covers part) (own : Contained p part)
      (ready : part.ready s) :
      (∃ t, base.reply s t) ∧ ∀ t, base.reply s t → Frozen p s.mem t.mem :=
    have ⟨_, live, allowed⟩ := cover s ready
    ⟨live, fun t reply => own s t ready (allowed t reply)⟩
  rcases call with ready | ready | ready | ready | ready | ready
  · obtain ⟨-, live, allowed⟩ := behind s ready
    exact ⟨live, fun t reply x no => (allowed t reply).2 x fun yes => no (le.2.2 x yes)⟩
  · exact go h.bytes byte_contained ready
  · exact go h.helpers helpers_contained ready
  · exact go h.compare (fun s t ready reply => .changes reply.2.1
      (List.forall_mem_singleton.mpr ready.scratch.2)) ready
  · exact go h.locks (fun s t ready reply => .changes reply.2.2 (List.forall_mem_cons.mpr
      ⟨ready.scratch.2, List.forall_mem_singleton.mpr ready.target.2.1⟩)) ready
  · exact go h.marks (fun s t ready reply => .changes reply.2 (List.forall_mem_cons.mpr
      ⟨ready.scratch.2, List.forall_mem_singleton.mpr ready.target.2.1⟩)) ready

/-- The library `lib` in a run that starts with the memory `m`. Each reply is also a state that the
real run reaches with the functions of `base`. -/
def reached (p : Permissions) (m : Memory) (base lib : Library) : Library where
  ready := lib.ready
  reply s t := lib.reply s t ∧ (Frozen p m s.mem → Visits (Step p) base s t)

/-- It has the contracts of `lib` if the code meets them. -/
theorem reached_covers (live : ∀ s, lib.ready s → ∃ t, lib.reply s t)
    (code : ∀ s, lib.ready s → Frozen p m s.mem → Leads p base s (lib.reply s)) :
    (reached p m base lib).Covers lib := by
  refine fun s ready => ⟨ready, ?_, fun t reply => reply.1⟩
  by_cases same : Frozen p m s.mem
  · refine (code s ready same).visits (fun _ => ∃ t, (reached p m base lib).reply s t)
      (fun t done => ⟨t, done.1, fun _ => done.2⟩) (fun _ _ _ => id) fun _ _ ⟨t, reply⟩ next =>
        next t reply
  · exact (live s ready).imp fun t reply => ⟨reply, fun same' => absurd same' same⟩

/-- A run with this library goes only through states of the real run. -/
theorem reached_visits (keep : Contained p lib)
    (seen : Visits (CheckedStep p) (reached p s.mem base lib) s t) :
    Visits (Step p) base s t ∧ Frozen p s.mem t.mem := by
  induction seen with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ one ih =>
    obtain ⟨seen, same⟩ := ih
    rcases one with step | ⟨ready, reply, real⟩
    · exact ⟨seen.tail (.inl (.inl step)), same.trans fun _ => Step.frame (.inl step)⟩
    · exact ⟨seen.trans (real same), same.trans (keep _ _ ready reply)⟩

/-- Replace the contracts of the hash functions by the linked code, for the callers of the signature
cache and for the code of the cache. -/
theorem CacheAssumed.hashed (below : CacheAssumed p T I base)
    (behind : Behind q rs blank outer base) (apart : Imported I) (blind : q.Blind rs)
    (le : q.Within p) (prog : ∀ g, Program g p cell s.mem)
    (run : ∀ low : Library, Serves low p T I → Behind q rs blank (withHashes q outer) low →
      (∀ t, Visits (CheckedStep p) low s t → Visits (Step p) base s t) →
      RV64.Served p low post s) :
    Leads p base s post := by
  let small := base.only (Called p rs blank T I outer)
  have narrow : CacheAssumed p T I small := below.narrow
  have own : Behind q rs blank outer small := fun s ready =>
    have ⟨admitted, answer⟩ := behind s ready
    ⟨⟨admitted, .inl ready⟩, answer⟩
  have contained : Contained p small := fun s t ready =>
    (below.answered le behind ready.2).2 t
  have live : ∀ s, small.ready s → ∃ t, small.reply s t := fun s ready =>
    (below.answered le behind ready.2).1
  have code : ∀ t, (withHashes p small).ready t → Frozen p s.mem t.mem →
      Leads p small t ((withHashes p small).reply t) := fun t ready same =>
    withHashes_code (fun g => (prog g).frozen same) narrow.helpers contained live ready
  have whole := withHashes_contained contained
  have cover : (reached p s.mem small (withHashes p small)).Covers (withHashes p small) :=
    reached_covers (fun s ready => ?_) code
  · have srv := narrow.serves apart
    have widen : base.Covers small := fun s ready => ⟨ready.1, live s ready, fun _ => id⟩
    refine Served.widen (Leads.implement (Leads.of (run _ ⟨covers_trans cover srv.sha,
      covers_trans cover srv.compare, covers_trans cover srv.locks, covers_trans cover srv.marks⟩
      ((withHashes_behind blind le own).covers cover) fun t seen => ?_))
      (fun _ _ ready reply => whole _ _ ready reply.1) fun t ready same =>
        (code t ready same).visits.mono fun u done => ⟨done.1, fun _ => done.2⟩) widen
    refine Relation.ReflTransGen.mono (fun _ _ => ?_) _ _ (reached_visits whole seen).1
    exact Or.imp_right fun one => ⟨one.1.1, one.2⟩
  · rcases ready with ⟨in_, ready⟩ | ⟨out, ⟨in_, ready⟩ | ⟨out', ready⟩⟩
    · exact (CoreSha.library_replies ready).imp fun t reply =>
        ⟨fun _ => reply, fun out => absurd in_ out⟩
    · exact (CoreShortHash.library_replies ready).imp fun t reply =>
        ⟨fun one => absurd one out, fun _ => ⟨fun _ => reply, fun no => absurd in_ no⟩⟩
    · exact (live _ ready).imp fun t reply =>
        ⟨fun one => absurd one out, fun _ => ⟨fun one => absurd one out', fun _ => reply⟩⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
