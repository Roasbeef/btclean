import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Images
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Library
import BtcLean.Impl.ISA.RV64.Chain.Sealed
import BtcLean.Impl.ISA.RV64.CoreSlotLibrary

/-!
  # The allocator of the model

  The upper half of the user addresses belongs to the allocator. At the start it has no
  block. It serves 2^29 requests of up to 56 KiB.

  Checked claims:
  * `arenaHeap_allocator`: the allocator meets its contract, and its blocks are writable.
  * `arenaHeap_room`: the number of requests.
  * `arenaHeap_owned`: the bytes below the arena are in use.
  * `arena_sealed`: the arena stays writable if the program may not write other bytes any more.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

/-- The start of the memory of the allocator. -/
abbrev arena : Word := 0x400000000000#64

private theorem arena_address {i : Nat} (lt : i < 2 ^ 46) :
    (arena + word i).toNat = 2 ^ 46 + i := by
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The program may use the arena. -/
theorem arena_data : ∀ i < 2 ^ 46, Data access (arena + word i) := fun i lt => by
  have at_ := arena_address lt
  have low : (arena + word i).toNat < 2 ^ 47 := by omega
  refine ⟨⟨low, fun zero => ?_⟩, low, ?_⟩
  · rw [zero] at at_
    exact absurd at_ (by change 0 ≠ _; omega)
  · change 2 ^ 31 ≤ (arena + word i).toNat
    omega

/-- The allocator of a program that may use the arena. The memory `blank` has no block. -/
def arenaHeap {p : Permissions} (own : ∀ i < 2 ^ 46, Data p (arena + word i)) (blank : Memory) :
    Heap (Data p) := SlotHeap.slotHeap (Data p) blank arena own

/-- The allocator. The memory `blank` has no block. -/
def coreHeap (blank : Memory) : Heap (Data access) := arenaHeap arena_data blank

variable {p : Permissions} {own : ∀ i < 2 ^ 46, Data p (arena + word i)} {blank m : Memory}
  {S : List (Word × Nat)} {a : Word} {n k : Nat}

/-- The arena has no sealed byte if the sealed ranges lie below it. -/
theorem arena_sealed (low : ∀ s ∈ S, s.1.toNat + s.2 ≤ 2 ^ 46) (i : Nat) (lt : i < 2 ^ 46) :
    Data (access.sealed S) (arena + word i) := by
  have at_ := arena_address lt
  refine ⟨(arena_data i lt).1, (arena_data i lt).2, outside_iff.mpr fun s mem hit => ?_⟩
  have hit : (arena + word i - s.1).toNat < s.2 := hit
  have := low s mem
  rw [BitVec.toNat_sub, at_] at hit
  omega

/-- It meets the contract. -/
theorem arenaHeap_allocator : Allocator p (arenaHeap own blank) where
  live s ready := CoreSpend.slotLibrary_replies own (by decide) (by decide) (by decide) ready
  blocks m a n := by
    rintro ⟨i, lt, rfl, pos, rfl⟩
    have most := SlotHeap.size_le (w := 2 ^ 46) (blank := blank) (arena := arena) (m := m) (i := i)
    have fits := SlotHeap.size_fits pos
    have more := SlotHeap.units_bytes (n := SlotHeap.size (2 ^ 46) blank arena m i)
    have bound := (SlotHeap.slots_le (2 ^ 46)).1.resolve_left (by omega)
    have place (j : Nat) (small : j ≤ SlotHeap.size (2 ^ 46) blank arena m i) :
        65536 * (SlotHeap.table (2 ^ 46) + i) + j < 2 ^ 46 := by omega
    have start := arena_address (place 0 (Nat.zero_le _))
    have at_ : SlotHeap.slot (2 ^ 46) arena i =
        arena + word (65536 * (SlotHeap.table (2 ^ 46) + i) + 0) := rfl
    refine ⟨?_, fun j less => ?_⟩
    · rw [at_, start]
      have := place _ le_rfl
      omega
    · have own := (own _ (place j less.le)).2
      rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at own

/-- It meets the contract. -/
theorem arena_allocator : Allocator access (coreHeap blank) := arenaHeap_allocator

/-- The number of requests. -/
theorem arenaHeap_room (few : k ≤ 2 ^ 29) : (arenaHeap own m).room m k :=
  SlotHeap.room_blank (le_trans few (by decide))

/-- The number of requests. -/
theorem arena_room (few : k ≤ 2 ^ 29) : (coreHeap m).room m k := arenaHeap_room few

/-- Lower memory is in use. -/
theorem arenaHeap_owned (low : a.toNat + n ≤ 2 ^ 46) : (arenaHeap own blank).Owned m a n := by
  intro i lt near
  have near : (a + word i - arena).toNat < 2 ^ 46 := near
  have at_ : (a + word i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_sub, at_] at near
  change (2 ^ 64 - 2 ^ 46 + (a.toNat + i)) % 2 ^ 64 < 2 ^ 46 at near
  omega

/-- Lower memory is in use. -/
theorem arena_owned (low : a.toNat + n ≤ 2 ^ 46) : (coreHeap blank).Owned m a n :=
  arenaHeap_owned low

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
