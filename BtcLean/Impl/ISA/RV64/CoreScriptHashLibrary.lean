import BtcLean.Impl.ISA.RV64.CoreCheckSigLibrary
import BtcLean.Impl.ISA.RV64.CoreCompareLibrary
import BtcLean.Impl.ISA.RV64.CoreGuardLibrary
import BtcLean.Impl.ISA.RV64.CoreShortHashLibrary

/-!
  # The outside functions of RV64 VerifyScript as one library

  A P2SH spend calls the functions that CHECKSIG needs, and also
  RIPEMD-160, SHA-1, memcmp and the guard of static variables. Their entry
  addresses differ, so one library meets all contracts.

  Checked claims:
  * With the slot allocator the library covers every contract. The
    conditions of the P2SH theorems on calls can be met together.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Data heapLibrary secpLibrary checkSigLibrary checkSigLibrary_covers
  slotLibrary_replies)

variable {p : Permissions} {H : Heap (Data p)} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {s : State}

/-- The six contracts as one library. -/
def spendLibrary (p : Permissions) (H : Heap (Data p)) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) : Library :=
  (((checkSigLibrary p H encode pair).join (CoreShortHash.library p)).join (compareLibrary p)).join
    (guardLibrary p)

/-- The entries that the CHECKSIG library does not have. -/
private def otherEntries : List Word := [CoreShortHash.Service.construct.base .ripemd160,
  CoreShortHash.Service.write.base .ripemd160, CoreShortHash.Service.finalize.base .ripemd160,
  CoreShortHash.Service.construct.base .sha1, CoreShortHash.Service.write.base .sha1,
  CoreShortHash.Service.finalize.base .sha1, coreRV64MemcmpPLTBase, coreRV64GuardAcquireBase]

/-- No call of the CHECKSIG library starts at one of them. -/
private theorem other (ready : (checkSigLibrary p H encode pair).ready s) :
    s.pc ∉ otherEntries := by
  rcases ready with (heap | sha) | secp
  · obtain ⟨j, at_, -⟩ := heap
    rw [at_]
    cases j <;> decide
  · obtain ⟨j, entry, -⟩ := sha
    rw [entry.pc]
    cases j <;> decide
  · obtain ⟨j, at_, -⟩ := secp
    rw [at_]
    cases j <;> decide

/-- A call of the RIPEMD-160 and SHA-1 library starts at one of its six
entries. -/
private theorem ripemd (ready : (CoreShortHash.library p).ready s) :
    s.pc ∈ otherEntries ∧ s.pc ≠ coreRV64MemcmpPLTBase ∧ s.pc ≠ coreRV64GuardAcquireBase := by
  obtain ⟨j, h, at_, -⟩ := ready
  rw [at_]
  cases j <;> cases h <;> decide

/-- The two functions with one entry have different ones. -/
private theorem compare_guard (one : (compareLibrary p).ready s) : ¬(guardLibrary p).ready s :=
  fun two => absurd (one.1.symm.trans two.1) (by decide)

/-- The joined library covers all contracts if the storage functions always
answer. -/
theorem spendLibrary_covers
    (live : ∀ s, (heapLibrary H).ready s → ∃ t, (heapLibrary H).reply s t) :
    (spendLibrary p H encode pair).Covers (heapLibrary H) ∧
      (spendLibrary p H encode pair).Covers (CoreSha.library p) ∧
      (spendLibrary p H encode pair).Covers (secpLibrary p encode pair) ∧
      (spendLibrary p H encode pair).Covers (CoreShortHash.library p) ∧
      (spendLibrary p H encode pair).Covers (compareLibrary p) ∧
      (spendLibrary p H encode pair).Covers (guardLibrary p) := by
  obtain ⟨heap, sha, secp⟩ := checkSigLibrary_covers (p := p) (encode := encode) (pair := pair) live
  have first {part : Library} (cover : (checkSigLibrary p H encode pair).Covers part)
      (inside : ∀ s, part.ready s → (checkSigLibrary p H encode pair).ready s) :
      (spendLibrary p H encode pair).Covers part := by
    refine Library.join_left (Library.join_left (Library.join_left cover fun s one two => ?_)
      fun s one two => ?_) fun s one two => ?_
    · exact other (inside s one) (ripemd two).1
    · exact other (inside s one) (two.1 ▸ by decide)
    · exact other (inside s one) (two.1 ▸ by decide)
  refine ⟨first heap fun _ one => .inl (.inl one), first sha fun _ one => .inl (.inr one),
    first secp fun _ one => .inr one, ?_, ?_, ?_⟩
  · exact Library.join_left (Library.join_left (Library.join_right
      (.refl fun _ => CoreShortHash.library_replies) fun _ one two => other two (ripemd one).1)
      fun _ one two => (ripemd one).2.1 two.1) fun _ one two => (ripemd one).2.2 two.1
  · exact Library.join_left (Library.join_right (.refl fun _ _ => compareLibrary_replies)
      fun s one two => two.elim (fun two => other two (one.1 ▸ by decide))
        fun two => (ripemd two).2.1 one.1) fun _ => compare_guard
  · exact Library.join_right (.refl fun _ _ => guardLibrary_replies)
      fun s one two => (two.elim (fun two => two.elim (fun two => other two (one.1 ▸ by decide))
        fun two => (ripemd two).2.2 one.1) fun two => compare_guard two one)

/-- Each call has a reply that changes only writable bytes, if the storage
functions have such replies. -/
theorem spendLibrary_confined (heap : (heapLibrary H).Confined p.Keeps) :
    (spendLibrary p H encode pair).Confined p.Keeps := by
  refine (((CoreSpend.checkSigLibrary_confined heap).join short_confined fun s t one two =>
    absurd (ripemd two).1 (other one)).join compare_confined fun s t one two => ?_).join
      guard_confined fun s t one two => ?_
  · exact absurd one fun one => one.elim (fun one => other one (two.1 ▸ by decide))
      fun one => (ripemd one).2.1 two.1
  · exact absurd one fun one => one.elim (fun one => one.elim
      (fun one => other one (two.1 ▸ by decide)) fun one => (ripemd one).2.2 two.1)
      fun one => compare_guard one two

/-- With the slot allocator one library covers all contracts. -/
theorem slotSpendLibrary_covers {blank : Memory} {arena : Word} {w : Nat}
    (own : ∀ i < 2 ^ w, Data p (arena + word i)) (even : arena.toNat % 16 = 0)
    (low : 0 < arena.toNat) (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47) :
    ∃ lib : Library, lib.Covers (heapLibrary (slotHeap (Data p) blank arena own)) ∧
      lib.Covers (CoreSha.library p) ∧ lib.Covers (secpLibrary p encode pair) ∧
      lib.Covers (CoreShortHash.library p) ∧ lib.Covers (compareLibrary p) ∧
      lib.Covers (guardLibrary p) :=
  ⟨_, spendLibrary_covers fun _ => slotLibrary_replies own even low fit⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
