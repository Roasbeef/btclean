import BtcLean.Impl.ISA.X86.EvalPubKeyShortPartial

/-!
  # Overlapping copies for short DER fields

  The two arms combine a leading store with a potentially overlapping
  trailing store. The original source stays disjoint from the slot.

  Checked claims:
  * The stores fill every significant byte and preserve the leading zeros.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {m : Memory} {src dst : Word} {a : List UInt8}

/-- A short copy of four to seven bytes first fills the leading four
and then copies the final four, including their overlap. -/
def tinyWords (m : Memory) (src dst : Word) (n : Nat) : Memory :=
  let low := storeLE 4 m dst (readLE m src 4)
  storeLE 4 low (dst + word (n - 4)) (readLE low (src + word (n - 4)) 4)

/-- The shorter arm copies a single byte. If two or three bytes
are requested it then writes the final halfword. -/
def tinyBytes (m : Memory) (src dst : Word) (n : Nat) : Memory :=
  let low := storeLE 1 m dst (readLE m src 1)
  if n = 1 then low else
    storeLE 2 low (dst + word (n - 2)) (readLE low (src + word (n - 2)) 2)

/-- The two four-byte stores fill just the significant suffix.
When the stores overlap both write the same original bytes there. -/
theorem tinyWords_fill (source : FieldAt m src a)
    (zero : FieldAt m dst (List.replicate 32 0)) (gap : DisjointRead dst 32 src a.length)
    (lo : 4 ≤ a.length) (hi : a.length < 8) :
    PartialField m (tinyWords m src (dst + word (32 - a.length)) a.length) dst a a.length := by
  have first := (PartialField.initial zero (by omega)).store (off := 0) (width := 4)
    (n := 4) source gap (by decide) (by omega) (by omega)
  have last := first.store (off := a.length - 4) (width := 4)
    (n := a.length) source gap (by decide) (by omega) (by omega)
  rw [Nat.add_zero, show word 0 = 0#64 from rfl, BitVec.add_zero] at last
  unfold tinyWords
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact last

/-- A leading byte and the optional trailing halfword fill every
significant byte while leaving all the leading zero bytes intact. -/
theorem tinyBytes_fill (source : FieldAt m src a)
    (zero : FieldAt m dst (List.replicate 32 0)) (gap : DisjointRead dst 32 src a.length)
    (lo : 0 < a.length) (hi : a.length < 4) :
    PartialField m (tinyBytes m src (dst + word (32 - a.length)) a.length) dst a a.length := by
  have first := (PartialField.initial zero (by omega)).store (off := 0) (width := 1)
    (n := 1) source gap (by decide) (by omega) (by omega)
  rw [Nat.add_zero, show word 0 = 0#64 from rfl, BitVec.add_zero] at first
  unfold tinyBytes
  split
  · rename_i one
    exact one.symm ▸ first
  have last := first.store (off := a.length - 2) (width := 2)
    (n := a.length) source gap (by decide) (by omega) (by omega)
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact last

end BtcLean.Impl.ISA.X86.Eval.PubKey
