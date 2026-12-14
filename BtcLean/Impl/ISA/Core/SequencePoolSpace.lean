import BtcLean.Impl.ISA.Core.SequencePoolReader

/-!
  # Stack allocation at arbitrary push depth

  Each payload grows the occupied prefix by one fixed slot. A full
  stack of d entries receives a replacement array at capacity 2d.
  Its predecessor occupies 24d bytes, leaving 8d spare bytes before
  the new array. Both arrays remain protected during payload copying.

  Checked claims:
  * The first and doubled arrays satisfy the allocator's freshness condition.
  * The next payload is fresh while both arrays and the reader are live.
  * Every such live set is separate from the allocator's private bytes.
-/

namespace BtcLean.Impl.ISA.Core.SequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems)

open StackItems (withRegion)

variable {readable writable : Word → Prop}
variable {n d count cap : Nat} {live : Word → Prop} {items : Items} {x : Word}

/-- Each retained byte belongs either to an earlier payload or the
caller below the next slot, or to the separate temporary reader. -/
theorem Earlier.retained (h : Earlier live items) (small : cap ≤ 520)
    (held : withItems (withRegion live (reader cap) cap) items x) :
    x.toNat < 0x4000000 + 1024 * items.length ∨
      0x4400000 ≤ x.toNat ∧ x.toNat < 0x4500000 := by
  rcases held with (base | buf) | body
  · exact .inl (h x (.inl base))
  · exact .inr (in_reader small buf)
  exact .inl (h x (.inr body))

/-- All earlier bytes, occupied headers and temporary storage are
outside the next payload slot and below the end of the pools. -/
def Reserved (d : Nat) (keep : Word → Prop) : Prop :=
  ∀ a : Word, keep a → a.toNat < 0x4000000 + 1024 * d ∨
    0x4200000 ≤ a.toNat ∧ a.toNat < 0x4500000

/-- Protecting the reader and earlier payloads leaves the next slot free. -/
theorem Earlier.reserve (h : Earlier live items) (small : cap ≤ 520) :
    Reserved items.length (withItems (withRegion live (reader cap) cap) items) := by
  intro a held
  have := h.retained small held
  omega

/-- Including an entire array in the live set preserves the separation. -/
theorem Reserved.array (h : Reserved d live) (bound : count ≤ 2000) :
    Reserved d (withRegion live (headers count) (24 * count)) := by
  rintro a (old | slot)
  · exact h a old
  have := in_headers bound slot
  omega

/-- Every payload, including the first excess item, gets a fresh slot. -/
theorem Reserved.payloadFresh (h : Reserved d live) (access : Access readable writable)
    (depth : d ≤ 1000) (size : n ≤ 520) :
    Heap.Fresh live readable writable 0 0 (payload d) n := by
  have addr := payload_nat depth
  apply space access (by omega) (by omega) (by omega)
  intro a lo hi held
  have := h a held
  omega

/-- Allocator-private metadata above the heap is outside every
live region covered by the payload reservation. -/
theorem Reserved.privateByte (h : Reserved d live) (depth : d ≤ 1000)
    (addr : 0x90000000 ≤ x.toNat) : ¬live x := by
  intro held
  have := h x held
  omega

/-- A new header array has aligned space after the old array
and before the reader. The old array can be empty. -/
theorem Earlier.arrayFresh (h : Earlier live items) (access : Access readable writable)
    (depth : items.length ≤ 1000)
    (small : cap ≤ 520) (bound : count ≤ 2000) (gap : 2 * d ≤ count) :
    Heap.Fresh (withRegion (withItems (withRegion live (reader cap) cap) items)
        (headers d) (24 * d))
      readable writable 0 0 (headers count) (24 * count) := by
  have addr := headers_nat bound
  have prior := headers_nat (count := d) (by omega)
  apply space access (by omega) (by omega) (by omega)
  intro a lo hi held
  rcases held with prev | slot
  · have := h.retained small prev
    omega
  have := region (by omega) slot
  omega

/-- The initial 24-byte header lies outside all caller and reader bytes. -/
theorem Low.firstHeader (h : Low live) (access : Access readable writable)
    (small : cap ≤ 520) :
    Heap.Fresh (withRegion live (reader cap) cap) readable writable 0 0 (headers 1) 24 := by
  have first := h.empty.arrayFresh access (by decide) small (count := 1) (by decide)
    (d := 0) (by decide)
  exact StackItems.restrictFresh first (fun _ held => .inl (.inl held))

/-- The first payload is fresh outside the header and reader. -/
theorem Low.firstPayload (h : Low live) (access : Access readable writable)
    (small : cap ≤ 520) (size : n ≤ 520) :
    Heap.Fresh (withRegion (withRegion live (reader cap) cap) (headers 1) 24)
      readable writable 0 0 (payload 0) n := by
  have held := (h.empty.reserve small).array (count := 1) (by decide)
  apply StackItems.restrictFresh (held.payloadFresh access (by decide) size)
  intro x hx
  exact hx.imp_left (fun old => .inl old)

/-- The doubled array and the new data buffer are separately fresh
during the two calls on the growth path. -/
theorem Earlier.growth (h : Earlier live items) (access : Access readable writable)
    (depth : items.length ≤ 1000)
    (small : cap ≤ 520) (size : n ≤ 520) :
    let keep := withItems (withRegion live (reader cap) cap) items
    let d := items.length
    Heap.Fresh (withRegion keep (headers d) (24 * d)) readable writable
      0 0 (headers (2 * d)) (48 * d) ∧
    Heap.Fresh (withRegion (withRegion keep (headers d) (24 * d)) (headers (2 * d)) (48 * d))
      readable writable 0 0 (payload d) n := by
  have room : 2 * items.length ≤ 2000 := by omega
  have fresh := h.arrayFresh access depth small room (le_refl _)
  have held := ((h.reserve small).array (count := items.length) (by omega)).array room
  rw [show 24 * (2 * items.length) = 48 * items.length by omega] at fresh held
  exact ⟨fresh, held.payloadFresh access depth size⟩

end BtcLean.Impl.ISA.Core.SequencePool
