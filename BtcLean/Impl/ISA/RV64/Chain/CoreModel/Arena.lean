import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Images
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Library
import BtcLean.Impl.ISA.RV64.CoreSlotLibrary

/-!
  # The allocator of the model

  The upper half of the user addresses belongs to the allocator. At the start it has no
  block. It serves 2^29 requests of up to 56 KiB.

  Checked claims:
  * `arena_allocator`: the allocator meets its contract, and its blocks are writable.
  * `arena_room`: the number of requests.
  * `arena_owned`: the bytes below the arena are in use.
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

private theorem arena_data : ∀ i < 2 ^ 46, Data access (arena + word i) := fun i lt => by
  have at_ := arena_address lt
  refine ⟨fun zero => ?_, ?_⟩
  · rw [zero] at at_
    exact absurd at_ (by change 0 ≠ _; omega)
  · change 2 ^ 31 ≤ (arena + word i).toNat ∧ (arena + word i).toNat < 2 ^ 47
    omega

/-- The allocator. The memory `blank` has no block. -/
def coreHeap (blank : Memory) : Heap (Data access) :=
  SlotHeap.slotHeap (Data access) blank arena arena_data

variable {blank m : Memory} {a : Word} {n k : Nat}

/-- It meets the contract. -/
theorem arena_allocator : Allocator access (coreHeap blank) where
  live s ready := CoreSpend.slotLibrary_replies arena_data (by decide) (by decide) (by decide) ready
  blocks m a n := by
    rintro ⟨i, lt, rfl, pos, rfl⟩
    have most := SlotHeap.size_le (w := 46) (blank := blank) (arena := arena) (m := m) (i := i)
    have fits := SlotHeap.size_fits pos
    have more := SlotHeap.units_bytes (n := SlotHeap.size 46 blank arena m i)
    have bound := SlotHeap.slots_le 46
    have place (j : Nat) (small : j ≤ SlotHeap.size 46 blank arena m i) :
        65536 * (SlotHeap.slots 46 + i) + j < 2 ^ 46 := by omega
    have start := arena_address (place 0 (Nat.zero_le _))
    have at_ : SlotHeap.slot 46 arena i = arena + word (65536 * (SlotHeap.slots 46 + i) + 0) := rfl
    refine ⟨?_, fun j less => ?_⟩
    · rw [at_, start]
      have := place _ le_rfl
      omega
    · have own := (arena_data _ (place j less.le)).2
      rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at own

/-- The number of requests. -/
theorem arena_room (few : k ≤ 2 ^ 29) : (coreHeap m).room m k :=
  SlotHeap.room_blank (le_trans few (by decide))

/-- Lower memory is in use. -/
theorem arena_owned (low : a.toNat + n ≤ 2 ^ 46) : (coreHeap blank).Owned m a n := by
  intro i lt near
  have near : (a + word i - arena).toNat < 2 ^ 46 := near
  have at_ : (a + word i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_sub, at_] at near
  change (2 ^ 64 - 2 ^ 46 + (a.toNat + i)) % 2 ^ 64 < 2 ^ 46 at near
  omega

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
