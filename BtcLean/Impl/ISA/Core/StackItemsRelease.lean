import BtcLean.Impl.ISA.Core.StackItemsAppend

/-!
  # Releasing the payloads of a Core stack

  A destructor walks the vector array in push order. Each call may
  overwrite the released payload while retaining the whole array,
  the remaining payloads and the caller's protected memory.

  Checked claims:
  * Appending a fresh payload keeps the array disjoint from all payloads.
  * The first payload can be released without losing the remaining storage.
  * Preserving the restricted live set keeps all later vectors intact.
-/

namespace BtcLean.Impl.ISA.Core.StackItems

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word Keeps)

variable {items rest : Items} {ptr array old addr : Word}
  {bytes : List UInt8} {m out : Memory} {live more readable writable : Word → Prop}
  {n k : Nat}


/-- An empty stack adds no protected bytes. -/
theorem withItems_nil : withItems live [] = live := by
  funext x
  apply propext
  simp [withItems]

/-- Appending an item protects precisely its bytes in addition to
the previous live ranges. -/
theorem withItems_append :
    withItems live (items ++ [(ptr, bytes)]) =
      withRegion (withItems live items) ptr bytes.length := by
  funext x
  apply propext
  simp [withItems, withRegion, or_and_right, exists_or, or_assoc]

/-- The array stays disjoint from all payloads after adding a new
allocation outside it and all earlier payloads. -/
theorem Owned.appendWithArray (h : Owned live readable writable items)
    (pos : 0 < bytes.length)
    (slots : Heap.Fresh (withItems live items) readable writable 0 0 array n)
    (fresh : Heap.Fresh (withRegion (withItems live items) array n)
      readable writable 0 0 ptr bytes.length) :
    Owned live readable writable (items ++ [(ptr, bytes)]) ∧
    Heap.Fresh (withItems live (items ++ [(ptr, bytes)])) readable writable 0 0 array n := by
  rw [withItems_append]
  exact ⟨h.append pos (restrictFresh fresh fun _ hx => .inl hx),
    extendFresh slots (fresh.apart (regionSpan _ slots.2.1.1))⟩

/-- The entire first payload lies outside the live set needed after its
release. That set covers the full array, which remains disjoint from
the later payloads. -/
theorem Owned.release (h : Owned live readable writable ((ptr, bytes) :: rest))
    (slots : Heap.Fresh (withItems live ((ptr, bytes) :: rest)) readable writable 0 0 array n) :
    Span (fun x => ¬withItems (withRegion live array n) rest x) ptr bytes.length ∧
    Span (withItems (withRegion live array n) rest) array n ∧
    Heap.Fresh (withItems live rest) readable writable 0 0 array n :=
  ⟨(h.extended slots).head.2.1.2.2, prior rest (regionSpan _ slots.2.1.1),
    restrictFresh slots fun _ => dropHead⟩

/-- Preserving the later payloads and the occupied array interval
leaves the exact contents at the next slot. The released bytes may
have changed. -/
theorem Contents.released (h : Contents m addr ((ptr, bytes) :: rest))
    (owned : Owned live readable writable ((ptr, bytes) :: rest))
    (space : Span live addr (24 * (rest.length + 1)))
    (keep : Keeps (withItems live rest) m out) : Contents out (addr + 24) rest :=
  h.tail.kept owned.tail (space.field 24 (24 * rest.length) (by omega)) keep


end BtcLean.Impl.ISA.Core.StackItems
