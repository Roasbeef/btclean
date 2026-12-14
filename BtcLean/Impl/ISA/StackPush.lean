import BtcLean.Impl.ISA.RV64.EngineHeaders

/-!
  # The btcd data stack after pushing a slice

  Both linked dispatchers increment the stack depth, store the
  incoming length and capacity, and then install the data pointer
  in the next 24-byte slot. The script bytes stay in their original
  backing storage.

  Checked claims:
  * Only the depth and the selected slot can change.
  * The stack header records the new depth and the pushed item
    has the exact incoming pointer, length and capacity.
  * For a representable array the new slot misses all prior items.
-/

namespace BtcLean.Impl.ISA.StackPush

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {vm main : Word} {d slots : Nat}

/-- The first unoccupied slice header follows the d existing items. -/
def slot (main : Word) (d : Nat) : Word := main + word (24 * d)

/-- The four stores increment the depth and publish a single slice
with the pointer written last. -/
def write (m : Memory) (vm main : Word) (d : Nat) (ptr len cap : Word) : Memory :=
  let item := slot main d
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296) (word (d + 1)))
    (item + 8) len) (item + 16) cap) (item + 0) ptr

/-- After the depth store the three writes are confined to the selected slot. -/
theorem framed (m : Memory) (vm main : Word) (d : Nat) (ptr len cap : Word) :
    Framed (storeLE 8 m (vm + 296) (word (d + 1))) (write m vm main d ptr len cap)
      (slot main d) 24 := by
  unfold write
  exact Framed.write (by decide) (Framed.write (by decide)
    (Framed.write (by decide) (fun _ _ _ => rfl)))

/-- Any read disjoint from the depth and pushed item retains its value. -/
theorem read {a : Word} {n : Nat}
    (depth : DisjointRead (vm + 296) 8 a n) (item : DisjointRead (slot main d) 24 a n)
    (m : Memory) (ptr len cap : Word) :
    readLE (write m vm main d ptr len cap) a n = readLE m a n :=
  (framed _ _ _ _ _ _ _ _ _ item).trans (depth.read_store _ _)

/-- The stack header and pushed item read back the next depth and
the original data slice when the slot is outside the engine. -/
theorem fields (header : SliceAt m (vm + 288) main (word d) (word slots))
    (away : DisjointRead (slot main d) 24 vm 440) (ptr len cap : Word) :
    SliceAt (write m vm main d ptr len cap) (vm + 288) main (word (d + 1)) (word slots) ∧
    SliceAt (write m vm main d ptr len cap) (slot main d) ptr len cap := by
  have data : readLE m (vm + 288) 8 = main := by simpa using header.1
  have count : readLE m (vm + 304) 8 = word slots := by simpa [BitVec.add_assoc] using header.2.2
  have frame := framed m vm main d ptr len cap
  constructor
  · simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
      frame _ _ (away.field 288 8 (by decide)), frame _ _ (away.field 296 8 (by decide)),
      frame _ _ (away.field 304 8 (by decide))]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
    exact ⟨data, trivial, count⟩
  · simp (disch := decide) only [SliceAt, write, DisjointRead.read_field, Scan.read_eight]
    trivial

/-- With space in a representable backing array the selected slot is
disjoint from the complete prefix occupied by previous items. -/
theorem previous (main : Word) (space : d < slots) (fits : 24 * slots ≤ 2 ^ 64) :
    DisjointRead (slot main d) 24 main (24 * d) := by
  apply DisjointRead.flip
  intro i hi
  rw [slot, BitVec.add_assoc, BitVec.add_comm main, BitVec.add_sub_cancel,
    BitVec.toNat_add, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.StackPush
