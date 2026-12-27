import BtcLean.Impl.ISA.X86.CacheOutside
import BtcLean.Impl.ISA.X86.HashedRun
import BtcLean.Impl.ISA.X86.HashesBehind

/-!
  # The linked signature cache with the linked hash functions on x86-64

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

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core (CacheTable)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Script (SignatureCache)
open CacheTables (Serves)
open CheckSig (Other asked)
open Wide

variable {q p : Permissions} {outer base lib low part : Library} {T : CacheTable}
  {blank m : Memory} {fs : Word} {post : State → Prop} {s t : State} {rs : List (Word × Nat)}

/-- The hashed bytes of an earlier signature in the log, or of a signature that the real run from
`s` checks. -/
def Passed (p : Permissions) (lib : Library) (cache : SignatureCache) (log : List (List UInt8))
    (s : State) (input : List UInt8) : Prop :=
  input ∈ log ∨ ∃ t, Visits (Step p) lib s t ∧ asked cache t = some input

/-- The contracts of the functions without proved code that the code of the cache and the hash
functions call. They are about the memory with the table. -/
structure CacheAssumed (p : Permissions) (T : CacheTable) (lib : Library) : Prop where
  /-- `memcpy` with little stack. -/
  helpers : lib.Covers (CoreSha256.helpers p)
  /-- The lock functions. -/
  locks : lib.Covers (CacheLock.library p T)

/-- A contract of a contract. -/
private theorem covers_trans (one : lib.Covers low) (two : low.Covers part) : lib.Covers part :=
  fun s ready =>
    have ⟨admitted, _, allowed⟩ := two s ready
    have ⟨yes, live, stronger⟩ := one s admitted
    ⟨yes, live, fun t reply => allowed t (stronger t reply)⟩

/-- A library with stronger contracts also answers the caller. -/
theorem _root_.BtcLean.Impl.ISA.X86.Behind.covers (behind : Behind q rs blank outer low)
    (cover : lib.Covers low) : Behind q rs blank outer lib := fun s ready =>
  have ⟨admitted, _, allowed⟩ := behind s ready
  have ⟨yes, live, stronger⟩ := cover s admitted
  ⟨yes, live, fun t reply => allowed t (stronger t reply)⟩

/-- It also answers a caller that assumes weaker contracts. -/
theorem _root_.BtcLean.Impl.ISA.X86.Behind.covered (behind : Behind q rs blank outer low)
    (cover : outer.Covers part) : Behind q rs blank part low := fun s ready =>
  have ⟨admitted, _, weaker⟩ := cover _ ready
  have ⟨yes, live, allowed⟩ := behind s admitted
  ⟨yes, live, fun t reply => ⟨weaker _ (allowed t reply).1, (allowed t reply).2⟩⟩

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
theorem CacheAssumed.serves (h : CacheAssumed p T base) : Serves (withHashes p base) p T where
  sha := withHashes_sha
  locks := withHashes_kept h.locks fun s ready => by
    obtain ⟨k, one, at_, -⟩ := ready.entry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl <;> rw [at_] <;> decide

/-- The calls that the callers make or that one of these contracts admits. -/
private def Called (p : Permissions) (rs : List (Word × Nat)) (blank : Memory) (T : CacheTable)
    (outer : Library) (s : State) : Prop :=
  outer.ready (hidden rs blank s) ∨ (CoreSha256.helpers p).ready s ∨ (CacheLock.library p T).ready s

/-- The part of the library for these calls. -/
private theorem CacheAssumed.narrow (h : CacheAssumed p T base) :
    CacheAssumed p T (base.only (Called p rs blank T outer)) where
  helpers := h.helpers.only fun _ ready => .inr (.inl ready)
  locks := h.locks.only fun _ ready => .inr (.inr ready)

/-- A reply for the callers changes only bytes that they can write. -/
private theorem conceal (blind : q.Blind rs) (le : q.Within p)
    (seen : Frozen (user q) (hide rs blank s.mem) (hide rs blank t.mem))
    (kept : q.Unwritten s.mem t.mem) : Frozen (user p) s.mem t.mem := by
  intro x no
  by_cases own : q.writable x
  · have out := blind.writable x own
    refine (hide_changes _ out).symm.trans ((seen x fun yes => no ?_).trans (hide_changes _ out))
    exact ⟨yes.1, le.2.2 x yes.2⟩
  · exact kept x own

/-- Such a call has a reply. Each reply changes only writable bytes and keeps the thread base. -/
private theorem CacheAssumed.answered (h : CacheAssumed p T base) (blind : q.Blind rs)
    (le : q.Within p) (keep : Contained q outer) (steady : Steady outer)
    (behind : Behind q rs blank outer base) (call : Called p rs blank T outer s) :
    (∃ t, base.reply s t) ∧
      ∀ t, base.reply s t → Frozen (user p) s.mem t.mem ∧ t.fsBase = s.fsBase := by
  have go {part : Library} (cover : base.Covers part) (own : Contained p part) (tls : Steady part)
      (ready : part.ready s) : (∃ t, base.reply s t) ∧
        ∀ t, base.reply s t → Frozen (user p) s.mem t.mem ∧ t.fsBase = s.fsBase :=
    have ⟨_, live, allowed⟩ := cover s ready
    ⟨live, fun t reply => ⟨own s t ready (allowed t reply), tls s t ready (allowed t reply)⟩⟩
  rcases call with ready | ready | ready
  · obtain ⟨-, live, allowed⟩ := behind s ready
    refine ⟨live, fun t reply => ?_⟩
    obtain ⟨reply, kept⟩ := allowed t reply
    exact ⟨conceal blind le (keep _ _ ready reply) kept,
      show (hidden rs blank t).fsBase = (hidden rs blank s).fsBase from steady _ _ ready reply⟩
  · exact go h.helpers helpers_contained helpers_steady ready
  · exact go h.locks (fun s t ready reply => frozen_changes reply.2.2 (List.forall_mem_cons.mpr
      ⟨ready.stack.scratch.2, List.forall_mem_singleton.mpr ready.target.2.1⟩))
      (fun s t _ reply => reply.1.tls) ready

/-- The library `lib` in a run that starts with the memory `m` and the thread base `fs`. Each reply
is also a state that the real run reaches with the functions of `base`. -/
def reached (p : Permissions) (m : Memory) (fs : Word) (base lib : Library) : Library where
  ready := lib.ready
  reply s t := lib.reply s t ∧
    (Frozen (user p) m s.mem → s.fsBase = fs → Visits (Step p) base s t)

/-- It has the contracts of `lib` if the code meets them. -/
theorem reached_covers (live : ∀ s, lib.ready s → ∃ t, lib.reply s t)
    (code : ∀ s, lib.ready s → Frozen (user p) m s.mem → s.fsBase = fs →
      Leads p base s (lib.reply s)) : (reached p m fs base lib).Covers lib := by
  refine fun s ready => ⟨ready, ?_, fun t reply => reply.1⟩
  by_cases same : Frozen (user p) m s.mem ∧ s.fsBase = fs
  · refine (code s ready same.1 same.2).visits (fun _ => ∃ t, (reached p m fs base lib).reply s t)
      (fun t done => ⟨t, done.1, fun _ _ => done.2⟩) (fun _ _ _ => id) fun _ _ ⟨t, reply⟩ next =>
        next t reply
  · exact (live s ready).imp fun t reply => ⟨reply, fun one two => absurd ⟨one, two⟩ same⟩

/-- A run with this library goes only through states of the real run. -/
theorem reached_visits (keep : Contained p lib) (steady : Steady lib)
    (seen : Visits (CheckedStep p) (reached p s.mem s.fsBase base lib) s t) :
    Visits (Step p) base s t ∧ Frozen (user p) s.mem t.mem ∧ t.fsBase = s.fsBase := by
  induction seen with
  | refl => exact ⟨.refl, .refl, rfl⟩
  | tail _ one ih =>
    obtain ⟨seen, same, tls⟩ := ih
    rcases one with step | ⟨ready, reply, real⟩
    · have path : Trace p _ _ := .single (.inl step)
      exact ⟨seen.tail (.inl (.inl step)), same.trans path.frozen, path.base.trans tls⟩
    · exact ⟨seen.trans (real same tls), same.trans (keep _ _ ready reply),
        (steady _ _ ready reply).trans tls⟩

/-- Replace the contracts of the hash functions by the linked code, for the callers of the signature
cache and for the code of the cache. -/
theorem CacheAssumed.hashed (below : CacheAssumed p T base) (keep : Contained q outer)
    (steady : Steady outer) (behind : Behind q rs blank outer base) (blind : q.Blind rs)
    (le : q.Within p) (long : CoreSha256.Program p s.fsBase s.mem)
    (short : ∀ g, CoreShortHash.Program g p s.fsBase s.mem)
    (run : ∀ low : Library, Serves low p T → Behind q rs blank (withHashes q outer) low →
      (∀ t, Visits (CheckedStep p) low s t → Visits (Step p) base s t) → Served p low post s) :
    Leads p base s post := by
  let small := base.only (Called p rs blank T outer)
  have narrow : CacheAssumed p T small := below.narrow
  have own : Behind q rs blank outer small := fun s ready =>
    have ⟨admitted, answer⟩ := behind s ready
    ⟨⟨admitted, .inl ready⟩, answer⟩
  have replies {t : State} (ready : small.ready t) :=
    below.answered blind le keep steady behind ready.2
  have contained : Contained p small := fun s t ready reply => ((replies ready).2 t reply).1
  have tls : Steady small := fun s t ready reply => ((replies ready).2 t reply).2
  have live : ∀ s, small.ready s → ∃ t, small.reply s t := fun s ready => (replies ready).1
  have code : ∀ t, (withHashes p small).ready t → Frozen (user p) s.mem t.mem →
      t.fsBase = s.fsBase → Leads p small t ((withHashes p small).reply t) :=
    fun t ready same tls => withHashes_code (tls ▸ long.frozen same)
      (fun g => tls ▸ (short g).frozen same) narrow.helpers contained live ready
  have whole := withHashes_contained contained
  have whole' := withHashes_steady (p := p) tls
  have cover : (reached p s.mem s.fsBase small (withHashes p small)).Covers (withHashes p small) :=
    reached_covers (fun s ready => ?_) code
  · have srv := narrow.serves
    have widen : base.Covers small := fun s ready => ⟨ready.1, live s ready, fun _ => id⟩
    refine ISA.Served.widen (Leads.implement (Leads.of (run _ ⟨covers_trans cover srv.sha,
      covers_trans cover srv.locks⟩ ((withHashes_behind blind le own).covers cover)
        fun t seen => ?_)) (fun _ _ ready reply => whole _ _ ready reply.1)
        (fun _ _ ready reply => whole' _ _ ready reply.1) fun t ready same tls =>
          (code t ready same tls).visits.mono fun u done => ⟨done.1, fun _ _ => done.2⟩) widen
    refine Relation.ReflTransGen.mono (fun _ _ => ?_) _ _ (reached_visits whole whole' seen).1
    exact Or.imp_right fun one => ⟨one.1.1, one.2⟩
  · rcases ready with ⟨in_, ready⟩ | ⟨out, ⟨in_, ready⟩ | ⟨out', ready⟩⟩
    · exact (CoreSha.library_replies ready).imp fun t reply =>
        ⟨fun _ => reply, fun out => absurd in_ out⟩
    · exact (CoreShortHash.library_replies ready).imp fun t reply =>
        ⟨fun one => absurd one out, fun _ => ⟨fun _ => reply, fun no => absurd in_ no⟩⟩
    · exact (live _ ready).imp fun t reply =>
        ⟨fun one => absurd one out, fun _ => ⟨fun one => absurd one out', fun _ => reply⟩⟩

end BtcLean.Impl.ISA.X86.ScriptHash
