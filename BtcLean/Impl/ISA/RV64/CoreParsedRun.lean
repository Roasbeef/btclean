import BtcLean.Impl.ISA.RV64.CoreHashedRun
import BtcLean.Impl.ISA.RV64.CoreParsersPlaced

/-!
  # Core's spend proofs with the linked parsers of secp256k1 on RV64

  VerifyScript parses public keys and signatures with four functions of
  libsecp256k1. The linked code of these functions gives the replies of their
  contracts, so a run needs no contract for them. Of libsecp256k1 the contracts
  of the signature checks and of the check of a tweaked key remain.

  Checked claims:
  * `Unparsed.parsed`: if a run succeeds with every library that has all
    contracts, it succeeds on the wide machine with the linked hash functions
    and parsers and the contracts of `Unparsed`. The code of the parsers has to
    be in memory.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (State Memory Word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Secp (secpSig)
open CoreSecp (secpPoint)
open CoreSpend (Data heapLibrary secpLibrary secpLibrary_replies throwLibrary SecpService)
open CoreShortHash (Program)
open Wide

/-- A call of one of the three parsers. -/
def parsing (s : State) : Prop :=
  s.pc ∈ [SecpService.key, .compact, .normalize].map SecpService.base

/-- A call of the parser of x-only keys. -/
def lifting (s : State) : Prop :=
  s.pc = XOnly.Service.parse.base

/-- The contract of the signature check, without the parsers. -/
def checking (p : Permissions) : Library :=
  (secpLibrary p secpPoint secpSig).only fun s => ¬parsing s

/-- The contracts of the other functions for x-only keys. -/
def tweaking (p : Permissions) : Library :=
  (XOnly.library p secpPoint).only fun s => ¬lifting s

/-- The library with the contracts of the parsers for their calls. -/
def withParsers (p : Permissions) (base : Library) : Library :=
  Library.patch parsing (secpLibrary p secpPoint secpSig)
    (Library.patch lifting (XOnly.library p secpPoint) base)

/-- The contracts of `Assumed` without the parsers of libsecp256k1. -/
structure Unparsed (p : Permissions) (H : Heap (Data p)) (F : Flight H) (lib : Library)
    (seat : Core.CacheSeat) (known : Option (List UInt8 → Bool)) : Prop where
  /-- The allocator, `memmove` and `memcpy`. -/
  heap : lib.Covers (heapLibrary H)
  /-- The exception runtime. -/
  raise : lib.Covers (throwLibrary H F)
  /-- `memcpy` and `memset`. -/
  bytes : lib.Covers (Chain.byteLibrary p)
  /-- `memcpy` with little stack and the byte swaps. -/
  helpers : lib.Covers (CoreSha256.helpers p)
  /-- The signature check of libsecp256k1 for ECDSA. -/
  check : lib.Covers (checking p)
  /-- The signature check for x-only keys, the check of a tweaked key and `memmove`. -/
  keys : lib.Covers (tweaking p)
  /-- The comparison of two byte ranges. -/
  compare : lib.Covers (compareLibrary p)
  /-- The test of a guard. -/
  guards : lib.Covers (guardLibrary p)
  /-- The lookups in the signature cache. -/
  lookup : lib.Covers (CacheGet.lookups p seat known)
  /-- A lookup may change the lock and the marks of the cache. -/
  idle : ∀ r ∈ seat.idle, Span p.writable r.1 r.2

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib base : Library}
  {pair : Nat → Nat → Vector UInt8 64} {encode : Point → Vector UInt8 64}
  {post : State → Prop} {s : State} {cell : BitVec 64} {seat : Core.CacheSeat}
  {known : Option (List UInt8 → Bool)}

/-- A library with all contracts has these. -/
theorem Assumed.unparsed (h : Assumed p H F lib secpPoint secpSig seat known) :
    Unparsed p H F lib seat known where
  heap := h.heap
  raise := h.raise
  bytes := h.bytes
  helpers := h.helpers
  check s ready := h.secp s ready.1
  keys s ready := h.keys s ready.1
  compare := h.compare
  guards := h.guards
  lookup := h.lookup
  idle := h.idle

/-- Contracts about other functions stay as they are. -/
private theorem withParsers_kept {part : Library} (cover : base.Covers part)
    (away : ∀ s, part.ready s →
      s.pc ∉ XOnly.Service.parse.base ::
        [SecpService.key, .compact, .normalize].map SecpService.base) :
    (withParsers p base).Covers part :=
  Library.patch_base (Library.patch_base cover fun s ready at_ =>
      away s ready (List.mem_cons.mpr (.inl at_)))
    fun s ready at_ => away s ready (List.mem_cons_of_mem _ at_)

/-- A call of an x-only function is not a call of a parser of ECDSA. -/
private theorem apart {s : State} (ready : (XOnly.library p secpPoint).ready s) : ¬parsing s := by
  obtain ⟨k, entry, -⟩ := ready
  unfold parsing
  rw [entry.pc]
  cases k <;> decide

/-- The library with the contracts of the parsers has all contracts. -/
theorem Unparsed.assumed (h : Unparsed p H F base seat known) :
    Assumed p H F (withParsers p base) secpPoint secpSig seat known where
  heap := withParsers_kept h.heap fun s ⟨k, at_, _⟩ => by
    rw [at_]
    cases k <;> decide
  raise := withParsers_kept h.raise fun s ⟨k, at_, _⟩ => by
    rw [at_]
    cases k <;> decide
  bytes := withParsers_kept h.bytes fun s ready => by
    rcases ready.2 with ⟨at_, -⟩ | ⟨at_, -⟩ <;> rw [at_] <;> decide
  helpers := withParsers_kept h.helpers fun s ⟨_, k, at_, _⟩ => by
    rw [at_]
    cases k <;> decide
  secp := Library.patch_own (fun _ => secpLibrary_replies)
    (Library.patch_base h.check fun s ready at_ => by
      obtain ⟨⟨k, pc, -⟩, -⟩ := ready
      rw [lifting, pc] at at_
      revert at_
      cases k <;> decide)
  keys := Library.patch_base (Library.patch_own (fun _ => XOnly.library_replies) h.keys)
    fun _ => apart
  compare := withParsers_kept h.compare fun s ready => ready.1 ▸ by decide
  guards := withParsers_kept h.guards fun s ready => ready.1 ▸ by decide
  lookup := withParsers_kept h.lookup fun s ready => CacheGet.lookups_entry ready ▸ by decide
  idle := h.idle

/-- The linked code of a parser gives the reply of its contract. -/
private theorem leads_parser (bytes : base.Covers (Chain.byteLibrary p))
    (code : ParsersLoaded p s.mem) (ready : (secpLibrary p secpPoint secpSig).ready s)
    (in_ : parsing s) : Leads p base s ((secpLibrary p secpPoint secpSig).reply s) := by
  obtain ⟨k, pc, -, entry, -, needs⟩ := ready
  have reply {t : State} (done : CoreSha.Back s t ∧ k.effect secpPoint secpSig s t) :
      (secpLibrary p secpPoint secpSig).reply s t :=
    ⟨done.1, fun j at_ => by
      obtain rfl := SecpService.base_inj (pc.symm.trans at_)
      exact done.2⟩
  cases k with
  | key =>
    obtain ⟨g, loaded, fine⟩ := code.key
    exact (CoreSecp.key_served bytes fine loaded pc entry needs).mono fun _ => reply
  | compact =>
    obtain ⟨g, loaded, fine⟩ := code.compact
    exact (CoreSecp.compact_served bytes fine loaded pc entry needs).mono fun _ => reply
  | normalize =>
    obtain ⟨g, loaded, fine⟩ := code.normalize
    exact (CoreSecp.normalize_served bytes fine loaded pc entry needs).mono fun _ => reply
  | verify =>
    rw [parsing, pc] at in_
    exact absurd in_ (by decide)

/-- The linked code of the parser of x-only keys gives the reply of its contract. -/
private theorem leads_lift (bytes : base.Covers (Chain.byteLibrary p))
    (code : ParsersLoaded p s.mem) (ready : (XOnly.library p secpPoint).ready s)
    (in_ : lifting s) : Leads p base s ((XOnly.library p secpPoint).reply s) := by
  obtain ⟨k, entry, needs⟩ := ready
  obtain rfl : k = .parse := XOnly.Service.base_inj (entry.pc.symm.trans in_)
  obtain ⟨g, loaded, fine⟩ := code.xonly
  refine (CoreSecp.xonly_served bytes fine loaded entry needs).mono fun t done => ⟨done.1, ?_⟩
  intro j at_
  obtain rfl := XOnly.Service.base_inj (entry.pc.symm.trans at_)
  exact done.2

/-- Replace the contracts of the hash functions and the parsers by the linked
code. -/
theorem Unparsed.parsed (h : Unparsed p H F lib seat known)
    (prog : ∀ g, Program g p cell s.mem) (parsers : ParsersLoaded p s.mem)
    (run : ∀ full : Library, full.Covers (throwLibrary H F) → Outside p H full secpPoint secpSig →
      full.Covers (XOnly.library p secpPoint) → full.Covers (CacheGet.lookups p seat known) →
      RV64.Served p full post s) :
    Leads p lib s post := by
  have all := h.assumed
  have small := all.narrow
  refine Leads.implement (small.hashed prog run) all.contained fun t ready same => ?_
  obtain ⟨admitted, asked⟩ := ready
  rcases admitted with ⟨in_, parser⟩ | ⟨out, rest⟩
  · exact (leads_parser h.bytes (parsers.frozen same) parser in_).mono fun u reply =>
      ⟨fun _ => reply, fun out => absurd in_ out⟩
  rcases rest with ⟨in_, parser⟩ | ⟨away, other⟩
  · exact (leads_lift h.bytes (parsers.frozen same) parser in_).mono fun u reply =>
      ⟨fun in_ => absurd in_ out, fun _ => ⟨fun _ => reply, fun away => absurd in_ away⟩⟩
  · obtain ⟨u, live⟩ := all.live ⟨.inr ⟨out, .inr ⟨away, other⟩⟩, asked⟩
    exact .call other ⟨u, (live.2 out).2 away⟩ fun v reply =>
      .done ⟨fun in_ => absurd in_ out,
        fun _ => ⟨fun in_ => absurd in_ away, fun _ => reply⟩⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
