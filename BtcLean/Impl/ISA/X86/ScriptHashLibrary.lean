import BtcLean.Impl.ISA.X86.CheckSigLibrary
import BtcLean.Impl.ISA.X86.CompareLibrary
import BtcLean.Impl.ISA.X86.CoreShortHashLibrary
import BtcLean.Impl.ISA.X86.PushOnlyLibrary

/-!
  # The outside functions of x86-64 VerifyScript as one library

  A P2SH spend calls the functions that CHECKSIG needs, and also RIPEMD-160,
  SHA-1, memcmp and IsPushOnly. Their entry addresses differ, so one library meets
  all contracts.

  Checked claims:
  * With the slot allocator the library covers every contract. The
    conditions of the P2SH theorems on calls can be met together.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (checkSigLibrary checkSigLibrary_covers)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {s : State}

/-- The six contracts as one library. -/
def spendLibrary (p : Permissions) (H : Heap (Data p)) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) : Library :=
  (((checkSigLibrary p H encode pair).join (CoreShortHash.library p)).join (compareLibrary p)).join
    (pushLibrary p)

/-- The entries that the CHECKSIG library does not have. -/
private def otherEntries : List Word := [CoreShortHash.Service.construct.base .ripemd160,
  CoreShortHash.Service.write.base .ripemd160, CoreShortHash.Service.finalize.base .ripemd160,
  CoreShortHash.Service.construct.base .sha1, CoreShortHash.Service.write.base .sha1,
  CoreShortHash.Service.finalize.base .sha1, coreAMD64MemcmpPLTBase, pushEntry]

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
    s.pc ∈ otherEntries ∧ s.pc ≠ coreAMD64MemcmpPLTBase ∧ s.pc ≠ pushEntry := by
  obtain ⟨j, h, at_, -⟩ := ready
  rw [at_]
  cases j <;> cases h <;> decide

/-- The two single entries differ. -/
private theorem single : coreAMD64MemcmpPLTBase ≠ pushEntry := by decide

/-- The joined library covers all contracts if the storage functions always
answer. -/
theorem spendLibrary_covers
    (live : ∀ s, (heapLibrary H).ready s → ∃ t, (heapLibrary H).reply s t) :
    (spendLibrary p H encode pair).Covers (heapLibrary H) ∧
      (spendLibrary p H encode pair).Covers (CoreSha.library p) ∧
      (spendLibrary p H encode pair).Covers (secpLibrary p encode pair) ∧
      (spendLibrary p H encode pair).Covers (CoreShortHash.library p) ∧
      (spendLibrary p H encode pair).Covers (compareLibrary p) ∧
      (spendLibrary p H encode pair).Covers (pushLibrary p) := by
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
        fun two => (ripemd two).2.1 one.1) fun _ one two => single (one.1.symm.trans two.1)
  · exact Library.join_right (.refl fun _ => pushLibrary_replies) fun s one two =>
      two.elim (fun two => two.elim (fun two => other two (one.1 ▸ by decide))
        fun two => (ripemd two).2.2 one.1) fun two => single (two.1.symm.trans one.1)

/-- With the slot allocator one library covers all contracts. -/
theorem slotSpendLibrary_covers {blank : Btcd.RiscV.Memory} {arena : Word}
    (own : ∀ i < 2 ^ 26, Data p (arena + word i)) (even : arena.toNat % 16 = 0)
    (low : 0 < arena.toNat) (fit : arena.toNat + 2 ^ 26 ≤ 2 ^ 47) :
    ∃ lib : Library, lib.Covers (heapLibrary (slotHeap (Data p) blank arena own)) ∧
      lib.Covers (CoreSha.library p) ∧ lib.Covers (secpLibrary p encode pair) ∧
      lib.Covers (CoreShortHash.library p) ∧ lib.Covers (compareLibrary p) ∧
      lib.Covers (pushLibrary p) :=
  ⟨_, spendLibrary_covers fun _ => slotLibrary_replies own even low fit⟩

end BtcLean.Impl.ISA.X86.ScriptHash
