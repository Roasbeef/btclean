import BtcLean.Impl.ISA.RV64.Decode.CopyLoop
import BtcLean.Impl.ISA.RV64.Decode.ItemPath

/-!
  # An input before the copy loops

  Checked claims:

  * `InputLink.path`: the way to the witness of the input is still there in the loops.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- In the memory `M`, the address of input `i` is at its place in the array at `P`. The input
is at `e`, and its witness has `c` items at `d`. The slices `cells` are at other places. -/
structure InputLink (G : Program) (W : List (Word × Nat)) (M : Memory)
    (cells : List (Word × List UInt8)) (P e d : Word) (i c : Nat) : Prop where
  /-- The address of the input. -/
  link : readLE M (P + BitVec.ofNat 64 (8 * i)) 8 = e
  /-- The number of items. -/
  size : readLE M (e + 72#64) 8 = BitVec.ofNat 64 c
  /-- The array of the items. -/
  array : readLE M (e + 64#64) 8 = d
  /-- There are not many. -/
  small : c < 2 ^ 32
  /-- The address can be read. -/
  shownQ : Shown G.p.readable 8 (P + BitVec.ofNat 64 (8 * i), 8)
  /-- The input can be read. -/
  shownE : Shown G.p.readable 8 (e, 96)
  /-- The address is a part of the transaction. -/
  inQ : Inside [(P + BitVec.ofNat 64 (8 * i), 8)] W
  /-- The slice of the witness is, too. -/
  inE : Inside [(e + 64#64, 24)] W
  /-- The loops do not change the address. -/
  farQ : ∀ b ∈ cells, Apart (P + BitVec.ofNat 64 (8 * i), 8) (b.1, 24)
  /-- They do not change the slice of the witness. -/
  farE : ∀ b ∈ cells, Apart (e + 64#64, 24) (b.1, 24)

variable {G : Program} {S : Given} {r : Nat → Word} {A : Activation} {f Z P e d : Word}
  {k T i c n : Nat} {W : List (Word × Nat)} {M heap : Memory}
  {done todo cells : List (Word × List UInt8)} {s : Arena} {bs : List UInt8}

/-- The way to the witness of the input is still there in the loops. -/
theorem InputLink.path (h : InputLink G W M cells P e d i c)
    (loop : CopyLoop G S r A f k Z T W M done todo heap s bs) (all : done ++ todo = cells)
    (count : readLE M (r 10 + 16#64) 8 = BitVec.ofNat 64 n)
    (head : readLE M (r 10 + 8#64) 8 = P) (lt : i < n) (few : n < 2 ^ 32)
    (index : readLE heap (r 2 + 18446744073709551344#64) 8 = BitVec.ofNat 64 i)
    (offset : readLE heap (r 2 + 18446744073709551424#64) 8 = BitVec.ofNat 64 (8 * i)) :
    ItemPath G r W Z T P e d n i c heap where
  slots := loop.slots
  index := index
  offset := offset
  count := (loop.msg.read (by region)).trans count
  head := (loop.msg.read (by region)).trans head
  link := ((loop.keep h.inQ (all ▸ h.farQ)).read (by region)).trans h.link
  size := ((loop.keep h.inE (all ▸ h.farE)).read (by region)).trans h.size
  array := ((loop.keep h.inE (all ▸ h.farE)).read (by region)).trans h.array
  lt := lt
  few := few
  small := h.small
  shownQ := h.shownQ
  shownE := h.shownE
  inQ := h.inQ
  inE := h.inE

end BtcLean.Impl.ISA.RV64.Decode
