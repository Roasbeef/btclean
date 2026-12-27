import BtcLean.Impl.ISA.LibraryBehind
import BtcLean.Impl.ISA.X86.CacheAsked
import BtcLean.Impl.ISA.X86.CacheCalls
import BtcLean.Impl.ISA.X86.ShaRevealed
import BtcLean.Impl.ISA.X86.TapSpendOutside

/-!
  # The outside functions of a spend that runs the cache code on x86-64

  The callers of the signature cache and the code of the cache use the same
  functions for SHA-256. The contracts of the callers speak about the view
  without the table. The contracts of the cache speak about the full memory.

  Checked claims:
  * One library meets both kinds of contracts. So the assumptions about the
    outside functions do not contradict each other.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core (CacheTable)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1 (Point)
open CacheTables (Serves)
open CheckSig (Other)

variable {q p : Permissions} {H : Heap (Data q)} {F : Flight H} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {T : CacheTable} {blank : Memory} {s t : State}

/-- The entries of all functions that the callers use. -/
def callerEntries : List Word :=
  [HeapService.malloc, .new, .realloc, .free, .delete, .move].map HeapService.base ++
  [CoreSha.Service.construct, .write, .finalize, .reset, .count, .output].map
    CoreSha.Service.base ++
  [SecpService.key, .compact, .normalize, .verify].map SecpService.base ++
  [CoreShortHash.Service.construct, .write, .finalize].flatMap
    (fun k => [k.base .ripemd160, k.base .sha1]) ++ [coreAMD64MemcmpPLTBase] ++
  [XOnly.Service.parse, .verify, .tweak, .move].map XOnly.Service.base ++ throwEntries

/-- Each call of a caller starts at one of them. -/
theorem caller_entry (ready : (callerLibrary q H F encode pair).ready s) :
    s.pc ∈ callerEntries := by
  rcases ready with (((((heap | sha) | secp) | short) | compare) | keys) | throws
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
  · obtain ⟨k, at_, -⟩ := keys
    rw [at_]
    cases k <;> decide
  · exact List.mem_append_right _ (throw_entry throws)

/-- None of them is the entry of a caching verifier. -/
theorem caller_other : Other (callerLibrary q H F encode pair) := fun _ ready =>
  ⟨fun at_ => absurd (at_ ▸ caller_entry ready) (by decide),
    fun at_ => absurd (at_ ▸ caller_entry ready) (by decide)⟩

/-- The functions that the code of the cache calls. -/
def tableLibrary (p : Permissions) (T : CacheTable) : Library :=
  (CoreSha.library p).join (CacheLock.library p T)

/-- A lock function starts at an address of its own. -/
private theorem lock_entry (ready : (CacheLock.library p T).ready s) : s.pc ∉ callerEntries := by
  obtain ⟨k, one, at_, -⟩ := ready.entry
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl <;> exact at_ ▸ by decide

/-- A function that hashes is one that the callers also use. -/
private theorem sha_entry (ready : (CoreSha.library p).ready s) : s.pc ∈ callerEntries := by
  obtain ⟨k, entry, -⟩ := ready
  rw [entry.pc]
  cases k <;> decide

/-- The library covers both contracts. -/
theorem tableLibrary_covers : Serves (tableLibrary p T) p T where
  sha := Library.join_left (.refl fun _ => CoreSha.library_replies)
    fun _ one two => lock_entry two (sha_entry one)
  locks := Library.join_right (.refl fun _ => CacheLock.library_replies)
    fun _ one two => lock_entry one (sha_entry two)

/-- The outside functions of the callers and of the cache as one library on the
full memory. -/
def linkedLibrary (q p : Permissions) (H : Heap (Data q)) (F : Flight H)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) (T : CacheTable)
    (blank : Memory) : Library :=
  (callerLibrary q H F encode pair).behind (tableLibrary p T) (hidden T.regions blank)
    (OwnWrites q)

/-- A reply that the callers' contract allows for the view also meets the
contract of the cache. -/
private theorem agree (blind : q.Blind T.regions)
    (functions : Outside q H (callerLibrary q H F encode pair) encode pair)
    (one : (callerLibrary q H F encode pair).ready (hidden T.regions blank s))
    (reply : (callerLibrary q H F encode pair).reply (hidden T.regions blank s)
      (hidden T.regions blank t)) (keep : OwnWrites q s t) : (tableLibrary p T).reply s t := by
  have own : (hidden T.regions blank s).pc ∈ callerEntries := caller_entry one
  refine ⟨fun sha => ?_, fun late => absurd (show s.pc ∈ callerEntries from own) (lock_entry late)⟩
  by_cases seen : (CoreSha.library q).ready (hidden T.regions blank s)
  · exact CoreSha.revealed blind (keep.same blind) seen ((functions.sha _ seen).2.2 _ reply)
  obtain ⟨k, entry, -⟩ := sha
  have at_ : (hidden T.regions blank s).pc = k.base := entry.pc
  rcases one with (((((heap | sha) | secp) | short) | compare) | keys) | throws
  · obtain ⟨j, start, -⟩ := heap
    exact absurd (start.symm.trans at_) (by cases j <;> cases k <;> decide)
  · exact absurd sha seen
  · obtain ⟨j, start, -⟩ := secp
    exact absurd (start.symm.trans at_) (by cases j <;> cases k <;> decide)
  · obtain ⟨j, h, start, -⟩ := short
    exact absurd (start.symm.trans at_) (by cases j <;> cases h <;> cases k <;> decide)
  · exact absurd (compare.1.symm.trans at_) (by cases k <;> decide)
  · obtain ⟨j, start, -⟩ := keys
    exact absurd (start.symm.trans at_) (by cases j <;> cases k <;> decide)
  · obtain ⟨j, start, -⟩ := throws
    exact absurd (start.symm.trans at_) (by cases j <;> cases k <;> decide)

/-- This library answers the callers and the code of the cache. -/
theorem linkedLibrary_serves (blind : q.Blind T.regions)
    (functions : Outside q H (callerLibrary q H F encode pair) encode pair)
    (live : (callerLibrary q H F encode pair).Confined (OwnWrites q)) :
    Behind q T.regions blank (callerLibrary q H F encode pair)
        (linkedLibrary q p H F encode pair T blank) ∧
      Serves (linkedLibrary q p H F encode pair T blank) p T := by
  have lift := fun s => confined_unhide (blank := blank) (s := s) live blind
  have fits := fun s t one (_ : (tableLibrary p T).ready s) =>
    agree (p := p) (s := s) (t := t) (blank := blank) blind functions one
  have go {part : Library} := Library.behind_inner (part := part) lift fits
  have table := tableLibrary_covers (p := p) (T := T)
  exact ⟨Library.behind_outer lift fits, go table.sha, go table.locks⟩

end BtcLean.Impl.ISA.X86.ScriptHash
