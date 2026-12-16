import BtcLean.Impl.ISA.Initial

/-!
  # A writer method table for the hash callback

  A successful runtime assertion can supply an interface table for a
  pointer to the digest. This models its 32 bytes independently of the
  runtime lookup, the caller's private stack and the digest contents.

  Checked claims:
  * Reads recover the interface, concrete type and method entry.
  * The unused hash and padding word is zero in this model.
  * Every read disjoint from the four words is unchanged.
-/

namespace BtcLean.Impl.ISA.WriterTable

open BtcLean.Impl.Btcd.RiscV

/-- The modeled dynamic table holds two type pointers, a zero word
and the implementation of the writer's only method. -/
def write (m : Memory) (addr writer pointer method : Word) : Memory :=
  let m := storeLE 8 m (addr + 0) writer
  let m := storeLE 8 m (addr + 8) pointer
  let m := storeLE 8 m (addr + 16) 0
  storeLE 8 m (addr + 24) method

/-- Only reads overlapping the table's 32 bytes can change. -/
theorem frame (m : Memory) (addr writer pointer method : Word) :
    Scan.Framed m (write m addr writer pointer method) addr 32 := by
  intro a n gap
  erw [write, (gap.storeField 24 8 (by decide)).read_store,
    (gap.storeField 16 8 (by decide)).read_store, (gap.storeField 8 8 (by decide)).read_store,
    (gap.storeField 0 8 (by decide)).read_store]

/-- Reading the four words recovers the requested interface, the
concrete pointer type, the zero word and the method entry. -/
theorem fields (m : Memory) (addr writer pointer method : Word) :
    let heap := write m addr writer pointer method
    readLE heap addr 8 = writer ∧ readLE heap (addr + 8) 8 = pointer ∧
    readLE heap (addr + 16) 8 = 0 ∧ readLE heap (addr + 24) 8 = method := by
  dsimp only [write]
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv => lhs; arg 2; rw [← BitVec.add_zero addr]
    simp (disch := decide) only [DisjointRead.read_field]
    exact Scan.read_eight ..
  all_goals simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

end BtcLean.Impl.ISA.WriterTable
