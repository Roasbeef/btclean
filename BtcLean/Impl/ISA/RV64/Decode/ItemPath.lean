import BtcLean.Impl.ISA.RV64.Decode.CopyInput

/-!
  # The way to a witness item

  The copy loop reads the address of a slice again after each call. The addresses and the
  numbers on this way do not change.

  Checked claims:

  * `ItemPath.same`: stores to other places keep the way.
  * `ItemPath.over`: other ranges can hold the way, too.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The way from the transaction to the witness of input `i`. The addresses of the inputs are at
`P`, the input is at `e`, and its witness is at `d`. The ranges `L` hold all of this. -/
structure ItemPath (G : Program) (r : Nat → Word) (L : List (Word × Nat)) (Z : Word) (T : Nat)
    (P e d : Word) (n i c : Nat) (m : Memory) : Prop where
  /-- The variables of the loop. -/
  slots : CopySlots r Z T m
  /-- The index of the input. -/
  index : readLE m (r 2 + 18446744073709551344#64) 8 = BitVec.ofNat 64 i
  /-- Its offset in the array of addresses. -/
  offset : readLE m (r 2 + 18446744073709551424#64) 8 = BitVec.ofNat 64 (8 * i)
  /-- The number of inputs. -/
  count : readLE m (r 10 + 16#64) 8 = BitVec.ofNat 64 n
  /-- The array of their addresses. -/
  head : readLE m (r 10 + 8#64) 8 = P
  /-- The address of the input. -/
  link : readLE m (P + BitVec.ofNat 64 (8 * i)) 8 = e
  /-- The number of items. -/
  size : readLE m (e + 72#64) 8 = BitVec.ofNat 64 c
  /-- The array of the items. -/
  array : readLE m (e + 64#64) 8 = d
  /-- There are more inputs. -/
  lt : i < n
  /-- There are not many. -/
  few : n < 2 ^ 32
  /-- There are not many. -/
  small : c < 2 ^ 32
  /-- The address can be read. -/
  shownQ : Shown G.p.readable 8 (P + BitVec.ofNat 64 (8 * i), 8)
  /-- The input can be read. -/
  shownE : Shown G.p.readable 8 (e, 96)
  /-- The address is in the other ranges. -/
  inQ : Inside [(P + BitVec.ofNat 64 (8 * i), 8)] L
  /-- The witness of the input is, too. -/
  inE : Inside [(e + 64#64, 24)] L

variable {G : Program} {r : Nat → Word} {L : List (Word × Nat)} {Z : Word} {T : Nat}
  {P e d : Word} {n i c : Nat} {m heap : Memory}

/-- Stores to other places keep the way. -/
theorem ItemPath.same (h : ItemPath G r L Z T P e d n i c m)
    (one : ∀ u ∈ L, Same u m heap) (two : Same (r 10, 64) m heap) (slots : CopySlots r Z T heap)
    (index : readLE heap (r 2 + 18446744073709551344#64) 8 = BitVec.ofNat 64 i)
    (offset : readLE heap (r 2 + 18446744073709551424#64) 8 = BitVec.ofNat 64 (8 * i)) :
    ItemPath G r L Z T P e d n i c heap :=
  { h with
    slots := slots
    index := index
    offset := offset
    count := (two.read (by region)).trans h.count
    head := (two.read (by region)).trans h.head
    link := ((same_inside h.inQ one).read (by region)).trans h.link
    size := ((same_inside h.inE one).read (by region)).trans h.size
    array := ((same_inside h.inE one).read (by region)).trans h.array }

/-- Other ranges can hold the way, too. -/
theorem ItemPath.over {L' : List (Word × Nat)} (h : ItemPath G r L Z T P e d n i c m)
    (one : Inside [(P + BitVec.ofNat 64 (8 * i), 8)] L') (two : Inside [(e + 64#64, 24)] L') :
    ItemPath G r L' Z T P e d n i c m :=
  { h with inQ := one, inE := two }

end BtcLean.Impl.ISA.RV64.Decode
