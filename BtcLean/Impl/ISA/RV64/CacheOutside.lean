import BtcLean.Impl.ISA.LibraryBehind
import BtcLean.Impl.ISA.RV64.CacheAsked
import BtcLean.Impl.ISA.RV64.CacheCalls
import BtcLean.Impl.ISA.RV64.CoreTaprootOutside
import BtcLean.Impl.ISA.RV64.ShaRevealed

/-!
  # The outside functions of a spend that runs the cache code on RV64

  The callers of the signature cache and the code of the cache use some of the
  same functions. The contracts of the callers speak about the view without the
  table. The contracts of the cache speak about the full memory.

  Checked claims:
  * One library meets both kinds of contracts. So the assumptions about the
    outside functions do not contradict each other.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core (CacheImports CacheTable)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point)
open CacheTables (Serves)
open CoreSpend (Copied Data HeapService Other SecpService ThrowService heapLibrary throwLibrary)

variable {q p : Permissions} {H : Heap (Data q)} {F : Flight H} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {T : CacheTable} {I : CacheImports} {blank : Memory}
  {s t : State}

/-- The entries of all functions that the callers use. -/
def callerEntries : List Word :=
  [HeapService.malloc, .new, .realloc, .free, .delete, .move, .copy].map HeapService.base ++
  [CoreSha.Service.construct, .write, .finalize, .reset, .count, .output, .copy, .fill].map
    CoreSha.Service.base ++
  [SecpService.key, .compact, .normalize, .verify].map SecpService.base ++
  [CoreShortHash.Service.construct, .write, .finalize].flatMap
    (fun k => [k.base .ripemd160, k.base .sha1]) ++
  [coreRV64MemcmpPLTBase, coreRV64GuardAcquireBase] ++
  [XOnly.Service.parse, .verify, .tweak, .move].map XOnly.Service.base ++ throwEntries

/-- Each call of a caller starts at one of them. -/
theorem caller_entry (ready : (callerLibrary q H F encode pair).ready s) :
    s.pc ∈ callerEntries := by
  rcases ready with ((((((heap | sha) | secp) | short) | compare) | guard_) | keys) | throws
  · obtain ⟨j, at_, -⟩ := heap
    rw [at_]
    cases j <;> decide
  · obtain ⟨j, entry, -⟩ := sha
    rw [entry.pc]
    cases j <;> decide
  · obtain ⟨j, at_, -⟩ := secp
    rw [at_]
    cases j <;> decide
  · obtain ⟨j, h, at_, -⟩ := short
    rw [at_]
    cases j <;> cases h <;> decide
  · rw [compare.1]
    decide
  · rw [guard_.1]
    decide
  · obtain ⟨k, entry, -⟩ := keys
    rw [entry.pc]
    cases k <;> decide
  · exact List.mem_append_right _ (throw_entry throws)

/-- None of them is the entry of a caching verifier. -/
theorem caller_other : Other (callerLibrary q H F encode pair) := fun _ ready =>
  ⟨fun at_ => absurd (at_ ▸ caller_entry ready) (by decide),
    fun at_ => absurd (at_ ▸ caller_entry ready) (by decide)⟩

/-- The functions that the code of the cache calls. -/
def tableLibrary (p : Permissions) (T : CacheTable) (I : CacheImports) : Library :=
  ((CoreSha.library p).join (Compare.library p)).join
    ((CacheLock.library p T I).join (AtomicByte.library p))

/-- The lock functions start at addresses of their own. -/
def Imported (I : CacheImports) : Prop :=
  ∀ a ∈ [I.read, I.write, I.unlock], a ∉ callerEntries ∧
    a ≠ CacheTableCode.fetchOr.base ∧ a ≠ CacheTableCode.fetchAnd.base

/-- A call of a lock function. -/
private theorem lock_entry (apart : Imported I) (ready : (CacheLock.library p T I).ready s) :
    s.pc ∉ callerEntries ∧ s.pc ≠ CacheTableCode.fetchOr.base ∧
      s.pc ≠ CacheTableCode.fetchAnd.base := by
  rcases ready.pc with at_ | at_ | at_ <;> rw [at_] <;> exact apart _ (by simp)

/-- A call of an atomic operation. -/
private theorem mark_entry (ready : (AtomicByte.library p).ready s) :
    s.pc ∉ callerEntries ∧
      (s.pc = CacheTableCode.fetchOr.base ∨ s.pc = CacheTableCode.fetchAnd.base) := by
  obtain ⟨k, one, at_, -⟩ := ready.entry
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl
  · exact ⟨at_ ▸ by decide, .inl at_⟩
  · exact ⟨at_ ▸ by decide, .inr at_⟩

/-- A call of a function that hashes, copies or compares. -/
private theorem plain_entry
    (ready : ((CoreSha.library p).join (Compare.library p)).ready s) : s.pc ∈ callerEntries := by
  rcases ready with ⟨k, entry, -⟩ | compare
  · rw [entry.pc]
    cases k <;> decide
  · rw [compare.pc]
    decide

/-- The library covers the four contracts. -/
theorem tableLibrary_covers (apart : Imported I) : Serves (tableLibrary p T I) p T I where
  sha := Library.join_left (Library.join_left (.refl fun _ => CoreSha.library_replies)
    fun s ⟨k, entry, _⟩ two => absurd (entry.pc.symm.trans two.pc) (by cases k <;> decide))
    fun s one two => two.elim (fun two => (lock_entry apart two).1 (plain_entry (.inl one)))
      fun two => (mark_entry two).1 (plain_entry (.inl one))
  compare := Library.join_left (Library.join_right (.refl fun _ => Compare.library_replies)
    fun s two ⟨k, entry, _⟩ => absurd (entry.pc.symm.trans two.pc) (by cases k <;> decide))
    fun s one two => two.elim (fun two => (lock_entry apart two).1 (plain_entry (.inr one)))
      fun two => (mark_entry two).1 (plain_entry (.inr one))
  locks := Library.join_right (Library.join_left (.refl fun _ => CacheLock.library_replies)
    fun s one two => (mark_entry two).2.elim (lock_entry apart one).2.1 (lock_entry apart one).2.2)
    fun s one two => (lock_entry apart one).1 (plain_entry two)
  marks := Library.join_right (Library.join_right (.refl fun _ => AtomicByte.library_replies)
    fun s one two => (mark_entry one).2.elim (lock_entry apart two).2.1 (lock_entry apart two).2.2)
    fun s one two => (mark_entry one).1 (plain_entry two)

/-- The outside functions of the callers and of the cache as one library on the
full memory. -/
def linkedLibrary (q p : Permissions) (H : Heap (Data q)) (F : Flight H)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) (T : CacheTable)
    (I : CacheImports) (blank : Memory) : Library :=
  (callerLibrary q H F encode pair).behind (tableLibrary p T I) (hidden T.regions blank) q.Keeps

/-- A call of memcpy that only the storage contract admits. -/
private theorem copy_reply (blind : q.Blind T.regions) (keep : q.Keeps s t)
    (pc : s.pc = CoreSha.Service.copy.base)
    (needs : HeapService.copy.needs H (hidden T.regions blank s))
    (reply : (heapLibrary H).reply (hidden T.regions blank s) (hidden T.regions blank t)) :
    (CoreSha.library p).reply s t := by
  obtain ⟨changes, bytes, result⟩ : Copied (hidden T.regions blank s) (hidden T.regions blank t) :=
    reply.2 .copy pc
  obtain ⟨⟨source, target, -⟩, -⟩ := needs
  refine ⟨⟨reply.1.pc, reply.1.top, reply.1.kept⟩, fun j at_ => ?_⟩
  obtain rfl := CoreSha.Service.base_inj (pc.symm.trans at_)
  refine ⟨(keep.same blind).changes (changes.mono (by
    simp [CoreSpend.heapScratch, CoreSha.Service.writes, hidden])), ?_, result⟩
  refine List.ofFn_inj.mpr (funext fun j => congrArg UInt8.ofBitVec ?_)
  have there := bytes j j.isLt
  change hide T.regions blank t.mem _ = hide T.regions blank s.mem _ at there
  rwa [hide_changes _ (blind.writable _ (target.2 j j.isLt)),
    hide_changes _ (blind.readable _ (source.2 j j.isLt))] at there

/-- A reply that the callers' contract allows for the view also meets the
contract of the cache. -/
private theorem agree (blind : q.Blind T.regions) (apart : Imported I)
    (functions : Outside q H (callerLibrary q H F encode pair) encode pair)
    (one : (callerLibrary q H F encode pair).ready (hidden T.regions blank s))
    (reply : (callerLibrary q H F encode pair).reply (hidden T.regions blank s)
      (hidden T.regions blank t)) (keep : q.Keeps s t) : (tableLibrary p T I).reply s t := by
  have own : (hidden T.regions blank s).pc ∈ callerEntries := caller_entry one
  refine ⟨fun _ => ⟨fun sha => ?_, fun compare => ?_⟩, fun late => ?_⟩
  · by_cases seen : (CoreSha.library q).ready (hidden T.regions blank s)
    · exact CoreSha.revealed blind (keep.same blind) seen ((functions.sha _ seen).2.2 _ reply)
    obtain ⟨k, entry, -⟩ := sha
    have at_ : (hidden T.regions blank s).pc = k.base := entry.pc
    rcases one with ((((((heap | sha) | secp) | short) | compare) | guard_) | keys) | throws
    · have stored := (functions.heap _ heap).2.2 _ reply
      obtain ⟨j, start, -, needs⟩ := heap
      obtain ⟨rfl, rfl⟩ : j = .copy ∧ k = .copy := by
        have same := start.symm.trans at_
        revert same
        cases j <;> cases k <;> decide
      exact copy_reply blind keep entry.pc needs stored
    · exact absurd sha seen
    · obtain ⟨j, start, -⟩ := secp
      exact absurd (start.symm.trans at_) (by cases j <;> cases k <;> decide)
    · obtain ⟨j, h, start, -⟩ := short
      exact absurd (start.symm.trans at_) (by cases j <;> cases h <;> cases k <;> decide)
    · exact absurd (compare.1.symm.trans at_) (by cases k <;> decide)
    · exact absurd (guard_.1.symm.trans at_) (by cases k <;> decide)
    · obtain ⟨j, start, -⟩ := keys
      exact absurd (start.pc.symm.trans at_) (by cases j <;> cases k <;> decide)
    · obtain ⟨j, start, -⟩ := throws
      exact absurd (start.symm.trans at_) (by cases j <;> cases k <;> decide)
  · have at_ : (hidden T.regions blank s).pc = coreRV64MemcmpPLTBase := compare.pc
    rcases one with ((((((heap | sha) | secp) | short) | compare) | guard_) | keys) | throws
    · obtain ⟨j, start, -⟩ := heap
      exact absurd (start.symm.trans at_) (by cases j <;> decide)
    · obtain ⟨j, start, -⟩ := sha
      exact absurd (start.pc.symm.trans at_) (by cases j <;> decide)
    · obtain ⟨j, start, -⟩ := secp
      exact absurd (start.symm.trans at_) (by cases j <;> decide)
    · obtain ⟨j, h, start, -⟩ := short
      exact absurd (start.symm.trans at_) (by cases j <;> cases h <;> decide)
    · exact Compare.revealed blind (keep.same blind) compare
        ((functions.compare _ compare).2.2 _ reply)
    · exact absurd (guard_.1.symm.trans at_) (by decide)
    · obtain ⟨j, start, -⟩ := keys
      exact absurd (start.pc.symm.trans at_) (by cases j <;> decide)
    · obtain ⟨j, start, -⟩ := throws
      exact absurd (start.symm.trans at_) (by cases j <;> decide)
  · exact late.elim (fun lock => absurd own (lock_entry apart lock).1)
      fun mark => absurd own (mark_entry mark).1

/-- This library answers the callers and the code of the cache. -/
theorem linkedLibrary_serves (blind : q.Blind T.regions) (apart : Imported I)
    (functions : Outside q H (callerLibrary q H F encode pair) encode pair)
    (live : (callerLibrary q H F encode pair).Confined q.Keeps) :
    Behind q T.regions blank (callerLibrary q H F encode pair)
        (linkedLibrary q p H F encode pair T I blank) ∧
      Serves (linkedLibrary q p H F encode pair T I blank) p T I := by
  have lift := fun s => confined_unhide (blank := blank) (s := s) live blind
  have fits := fun s t one (_ : (tableLibrary p T I).ready s) =>
    agree (p := p) (s := s) (t := t) (blank := blank) blind apart functions one
  have go {part : Library} := Library.behind_inner (part := part) lift fits
  have table := tableLibrary_covers (p := p) (T := T) apart
  exact ⟨Library.behind_outer lift fits, go table.sha, go table.compare, go table.locks,
    go table.marks⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
