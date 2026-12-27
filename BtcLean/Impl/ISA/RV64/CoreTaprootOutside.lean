import BtcLean.Impl.ISA.RV64.CacheGet
import BtcLean.Impl.ISA.RV64.CompareLibrary
import BtcLean.Impl.ISA.RV64.CoreThrowSpendLibrary
import BtcLean.Impl.ISA.RV64.XOnlyLibrary

/-!
  # The outside functions of a Taproot spend on RV64

  A Taproot spend also calls three functions of libsecp256k1 for x-only keys.
  Their contract says something about memmove too, and so does the contract of
  the storage functions. An answer that meets the second one meets both.

  Checked claims:
  * There are functions that meet the contracts of every spend before Taproot
    and the contract for x-only keys together.
  * The exception runtime and the lookup in a signature cache can join them.
    So no two assumptions about calls contradict each other.
  * Each call has a reply that changes only bytes that the caller may write.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SlotHeap (slotHeap)
open BtcLean.Impl.ISA.Core (CacheSeat)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 (Point)
open CoreSpend (Copied Data heapLibrary heapScratch slotLibrary_confined slotLibrary_replies
  throwLibrary throwLibrary_confined throwLibrary_replies)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {s t : State}

/-- The commitment check asks for the same comparison as P2WSH. -/
theorem Outside.order (h : Outside p H lib encode pair) : lib.Covers (Compare.library p) := by
  intro s ready
  exact h.compare s ⟨ready.pc, ⟨ready.aligned, ready.link, ready.scratch⟩, ready.left.1,
    ready.right.1, ready.left.2, ready.right.2⟩

/-- A call that the other contracts and the one for x-only keys both admit is a
memmove, and the storage contract says enough about it. -/
private theorem shared (one : (spendLibrary p H encode pair).ready s)
    (two : (XOnly.library p encode).ready s) (reply : (spendLibrary p H encode pair).reply s t) :
    (XOnly.library p encode).reply s t := by
  obtain ⟨k, entry, -⟩ := two
  have pc := entry.pc
  rcases one with (((((heap | sha) | secp) | short) | compare) | guard)
  · have stored : (heapLibrary H).reply s t :=
      (((((reply.1 (.inl (.inl (.inl (.inl heap))))).1 (.inl (.inl (.inl heap)))).1
        (.inl (.inl heap))).1 (.inl heap)).1 heap)
    obtain ⟨j, at_, -⟩ := heap
    have same := at_.symm.trans pc
    obtain ⟨rfl, rfl⟩ : j = .move ∧ k = .move := by
      revert same
      cases j <;> cases k <;> decide
    have done : Copied s t := stored.2 .move at_
    refine ⟨stored.1, fun i at_ => ?_⟩
    obtain rfl := XOnly.Service.base_inj (pc.symm.trans at_)
    refine ⟨done.1.parts ?_, List.ofFn_inj.mpr (funext fun j =>
      congrArg UInt8.ofBitVec (done.2.1 j j.isLt)), done.2.2⟩
    simp only [heapScratch, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    refine ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .refl⟩,
      ⟨_, List.mem_cons_self, fun x hit => ?_⟩⟩
    simp only [Hits, XOnly.scratch, XOnly.depth] at hit ⊢
    generalize s.regs 2 = sp at *
    bv_omega
  · exfalso
    obtain ⟨j, at_, -⟩ := sha
    rw [at_.pc] at pc
    revert pc
    cases j <;> cases k <;> decide
  · exfalso
    obtain ⟨j, at_, -⟩ := secp
    rw [at_] at pc
    revert pc
    cases j <;> cases k <;> decide
  · exfalso
    obtain ⟨j, h, at_, -⟩ := short
    rw [at_] at pc
    revert pc
    cases j <;> cases h <;> cases k <;> decide
  · exfalso
    rw [compare.1] at pc
    revert pc
    cases k <;> decide
  · exfalso
    rw [guard.1] at pc
    revert pc
    cases k <;> decide

/-- The contracts of a spend before Taproot and the one for x-only keys as one
library. -/
def tapSpendLibrary (p : Permissions) (H : Heap (Data p)) (encode : Point → Vector UInt8 64)
    (pair : Nat → Nat → Vector UInt8 64) : Library :=
  (spendLibrary p H encode pair).join (XOnly.library p encode)

/-- With the slot allocator this library is one for every spend, Taproot
included. -/
private theorem tapSpendLibrary_covers {p : Permissions} (blank : Memory) {arena : Word} {w : Nat}
    (own : ∀ i < 2 ^ w, Data p (arena + word i)) (even : arena.toNat % 16 = 0)
    (low : 0 < arena.toNat) (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) :
    Outside p (slotHeap (Data p) blank arena own)
        (tapSpendLibrary p (slotHeap (Data p) blank arena own) encode pair) encode pair ∧
      (tapSpendLibrary p (slotHeap (Data p) blank arena own) encode pair).Covers
        (XOnly.library p encode) := by
  obtain ⟨heap, sha, secp, short, compare, guards⟩ :=
    spendLibrary_covers (p := p) (H := slotHeap (Data p) blank arena own) (encode := encode)
      (pair := pair) fun _ => slotLibrary_replies own even low fit
  have first {part : Library} (cover : (spendLibrary p (slotHeap (Data p) blank arena own) encode
      pair).Covers part) :
      (tapSpendLibrary p (slotHeap (Data p) blank arena own) encode pair).Covers part := by
    intro s ready
    obtain ⟨one, ⟨t, reply⟩, allowed⟩ := cover s ready
    exact ⟨.inl one, ⟨t, fun _ => reply, fun two => shared one two reply⟩,
      fun t both => allowed t (both.1 one)⟩
  refine ⟨⟨first heap, first sha, first secp, first short, first compare, first guards⟩,
    fun s two => ⟨.inr two, ?_, fun t both => both.2 two⟩⟩
  by_cases one : (spendLibrary p (slotHeap (Data p) blank arena own) encode pair).ready s
  · obtain ⟨t, reply⟩ : ∃ t, (spendLibrary p (slotHeap (Data p) blank arena own) encode
        pair).reply s t := by
      rcases one with (((((one | one) | one) | one) | one) | one)
      · exact (heap s one).2.1
      · exact (sha s one).2.1
      · exact (secp s one).2.1
      · exact (short s one).2.1
      · exact (compare s one).2.1
      · exact (guards s one).2.1
    exact ⟨t, fun _ => reply, fun _ => shared one two reply⟩
  · obtain ⟨t, reply⟩ := XOnly.library_replies two
    exact ⟨t, fun other => absurd other one, fun _ => reply⟩

/-- With the slot allocator there is a library for every spend, Taproot
included. -/
theorem outside_taproot {p : Permissions} (blank : Memory) {arena : Word} {w : Nat}
    (own : ∀ i < 2 ^ w, Data p (arena + word i)) (even : arena.toNat % 16 = 0)
    (low : 0 < arena.toNat) (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) :
    ∃ lib, Outside p (slotHeap (Data p) blank arena own) lib encode pair ∧
      lib.Covers (XOnly.library p encode) :=
  ⟨_, tapSpendLibrary_covers blank own even low fit encode pair⟩

/-- No call of such a spend starts in the exception runtime. -/
private theorem tapSpend_entry (ready : (tapSpendLibrary p H encode pair).ready s) :
    s.pc ∉ throwEntries := by
  rcases ready with before | ⟨k, entry, -⟩
  · exact spend_entry before
  · rw [entry.pc]
    cases k <;> decide

/-- None starts at the lookup in a signature cache. -/
private theorem tapSpend_other (ready : (tapSpendLibrary p H encode pair).ready s) :
    s.pc ≠ coreRV64SignatureCacheGetBase := by
  rcases ready with ((((((heap | sha) | secp) | short) | compare) | guard_) | keys)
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

/-- Neither does a call of the exception runtime. -/
private theorem throw_other {F : Flight H} (ready : (throwLibrary H F).ready s) :
    s.pc ≠ coreRV64SignatureCacheGetBase := fun same =>
  absurd (same ▸ throw_entry ready) (by decide)

/-- The outside functions of every spend with the exception runtime. -/
def callerLibrary (p : Permissions) (H : Heap (Data p)) (F : Flight H)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) : Library :=
  (tapSpendLibrary p H encode pair).join (throwLibrary H F)

/-- With the slot allocator this library meets all contracts. -/
theorem callerLibrary_covers {p : Permissions} (blank : Memory) {arena : Word} {w : Nat}
    (own : ∀ i < 2 ^ w, Data p (arena + word i)) (even : arena.toNat % 16 = 0)
    (low : 0 < arena.toNat) (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) :
    (callerLibrary p (slotHeap (Data p) blank arena own) (Flight.free _) encode pair).Covers
        (throwLibrary (slotHeap (Data p) blank arena own) (Flight.free _)) ∧
      Outside p (slotHeap (Data p) blank arena own)
        (callerLibrary p (slotHeap (Data p) blank arena own) (Flight.free _) encode pair)
        encode pair ∧
      (callerLibrary p (slotHeap (Data p) blank arena own) (Flight.free _) encode pair).Covers
        (XOnly.library p encode) := by
  obtain ⟨⟨heap, sha, secp, short, compare, guards⟩, keys⟩ :=
    tapSpendLibrary_covers (p := p) blank own even low fit encode pair
  have old {part : Library} (cover : (tapSpendLibrary p (slotHeap (Data p) blank arena own) encode
      pair).Covers part) : (callerLibrary p (slotHeap (Data p) blank arena own) (Flight.free _)
        encode pair).Covers part :=
    Library.join_left cover fun s one two => tapSpend_entry (cover s one).1 (throw_entry two)
  exact ⟨Library.join_right (.refl fun _ => throwLibrary_replies own even low fit)
    fun _ one two => tapSpend_entry two (throw_entry one),
    ⟨old heap, old sha, old secp, old short, old compare, old guards⟩, old keys⟩

/-- With the slot allocator each call has a reply that changes only writable
bytes. -/
theorem callerLibrary_confined {p : Permissions} (blank : Memory) {arena : Word} {w : Nat}
    (own : ∀ i < 2 ^ w, Data p (arena + word i)) (even : arena.toNat % 16 = 0)
    (low : 0 < arena.toNat) (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) :
    (callerLibrary p (slotHeap (Data p) blank arena own) (Flight.free _) encode pair).Confined
      p.Keeps :=
  ((spendLibrary_confined fun _ => slotLibrary_confined own even low fit).join xonly_confined
    fun _ _ => shared).join (fun _ => throwLibrary_confined own even low fit) fun _ _ one two =>
      absurd (throw_entry two) (tapSpend_entry one)

/-- The exception runtime and the lookup in a signature cache can join this
library. -/
theorem outside_taproot_every {p : Permissions} (blank : Memory) {arena : Word} {w : Nat}
    (own : ∀ i < 2 ^ w, Data p (arena + word i)) (even : arena.toNat % 16 = 0)
    (low : 0 < arena.toNat) (fit : arena.toNat + 2 ^ w ≤ 2 ^ 47)
    (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) (seat : CacheSeat)
    (known : List UInt8 → Bool) :
    ∃ F : Flight (slotHeap (Data p) blank arena own), ∃ lib : Library,
      lib.Covers (throwLibrary _ F) ∧
      Outside p (slotHeap (Data p) blank arena own) lib encode pair ∧
      lib.Covers (XOnly.library p encode) ∧ lib.Covers (CacheGet.library p seat known) := by
  obtain ⟨raise, ⟨heap, sha, secp, short, compare, guards⟩, keys⟩ :=
    callerLibrary_covers (p := p) blank own even low fit encode pair
  have other : ∀ s, (callerLibrary p (slotHeap (Data p) blank arena own) (Flight.free _) encode
      pair).ready s → ¬(CacheGet.library p seat known).ready s := fun s ready get =>
    ready.elim tapSpend_other throw_other get.pc
  have old {part : Library} (cover : (callerLibrary p (slotHeap (Data p) blank arena own)
      (Flight.free _) encode pair).Covers part) :
      ((callerLibrary p (slotHeap (Data p) blank arena own) (Flight.free _) encode pair).join
        (CacheGet.library p seat known)).Covers part :=
    Library.join_left cover fun s one => other s (cover s one).1
  exact ⟨Flight.free _, _, old raise,
    ⟨old heap, old sha, old secp, old short, old compare, old guards⟩, old keys,
    Library.join_right (.refl fun _ => CacheGet.library_replies) fun s one two => other s two one⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
