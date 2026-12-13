import BtcLean.Impl.ISA.Core.Space

/-!
  # Installing the larger allocation in Core's output vector

  A growing assignment takes the whole new allocation. The finish and
  limit pointers therefore coincide after the reader updates the header.

  Checked claims:
  * The new header records the buffer and both end pointers.
  * The stores preserve the copied bytes and every other read outside
    the three pointer fields.
-/

namespace BtcLean.Impl.ISA.Core.Output

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The reader stores the fresh pointer first and writes its end twice. -/
def install (m : Memory) (vec fresh : Word) (n : Nat) : Memory :=
  store64 (store64 (store64 m vec fresh) (vec + 8) (fresh + word n))
    (vec + 16) (fresh + word n)

/-- The three stores leave the vector pointing at the entire new allocation. -/
theorem install_header (m : Memory) (vec fresh : Word) (n : Nat) :
    Header (install m vec fresh n) vec fresh (fresh + word n) (fresh + word n) := by
  have front (d : Word) (h : ∀ i : Fin 8, 8 ≤ (0 + BitVec.ofNat 64 i.val - d).toNat) :
      Apart (vec + d) vec 8 := by
    simpa using DisjointRead.atOffsets vec (dst := d) (src := 0) (width := 8) h
  have middle : Apart (vec + 16) (vec + 8) 8 := DisjointRead.atOffsets vec (by decide)
  exact ⟨((front 16 (by decide)).read_store _ _).trans <|
      ((front 8 (by decide)).read_store _ _).trans (readLE_store64 ..),
    (middle.read_store _ _).trans (readLE_store64 ..), readLE_store64 ..⟩

/-- Installing the vector preserves every read outside the header. -/
theorem install_frame (m : Memory) (vec fresh : Word) (n : Nat) :
    Framed m (install m vec fresh n) vec 24 := by
  apply Framed.write (by decide)
  apply Framed.write (by decide)
  intro a j safe
  exact (narrow safe (by decide : 8 ≤ 24)).read_store _ _

/-- After the update the caller can read the entire copied payload from
the new buffer, whose capacity is the payload length. -/
theorem install_holds {m : Memory} {vec fresh : Word} {data : List UInt8}
    (apart : DisjointRead vec 24 fresh data.length)
    (contents : ∀ i, ∀ hi : i < data.length, m (fresh + word i) = data[i].toBitVec) :
    Holds (install m vec fresh data.length) vec fresh (fresh + word data.length) data :=
  ⟨install_header .., fun i hi =>
    ((install_frame m vec fresh data.length).byte apart hi).trans (contents i hi)⟩

end BtcLean.Impl.ISA.Core.Output
