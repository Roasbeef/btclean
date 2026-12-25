import BtcLean.Impl.ISA.SliceReg
import BtcLean.Script.Taproot.Annex

/-!
  # The annex in the witness of a transaction input in btcd

  A transaction input holds its witness as a slice of byte slices. The key
  spend entry of btcd looks at the number of items and, with two or more
  items, at the last one.

  Checked claims:
  * The last item is the annex exactly if it starts with the tag byte.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot

/-- The address of the last item header in the witness of the input record
at `row`. -/
def lastItem (m : Memory) (row : Word) (witness : List (List UInt8)) : Word :=
  readLE m (row + 64) 8 + word (24 * witness.length - 24)

/-- The part of the witness that the key spend entry reads. -/
structure WitnessLast (P : Word → Prop) (m : Memory) (row : Word) (witness : List (List UInt8)) :
    Prop where
  /-- The number of items. -/
  count : readLE m (row + 72) 8 = word witness.length
  /-- The table of items fits in memory. -/
  fits : 24 * witness.length < 2 ^ 63
  /-- The header of the last item is aligned. -/
  aligned : 2 ≤ witness.length → (lastItem m row witness).toNat % 8 = 0
  /-- It lies in permitted memory. -/
  header : 2 ≤ witness.length → Span P (lastItem m row witness) 24
  /-- It describes the last item. -/
  item : ∀ bytes, 2 ≤ witness.length → witness.getLast? = some bytes →
    SliceAt P m (lastItem m row witness) bytes
  /-- An item that is not empty is not at address zero. -/
  place : ∀ bytes, 2 ≤ witness.length → witness.getLast? = some bytes → bytes ≠ [] →
    readLE m (lastItem m row witness) 8 ≠ 0

/-- The registers hold the slice of an optional annex. -/
def AnnexReg (P : Word → Prop) (m : Memory) (ptr len cap : Word) (annex : Option (List UInt8)) :
    Prop :=
  match annex with
  | some annex => ptr ≠ 0 ∧ SliceReg P m ptr len cap annex
  | none => ptr = 0

/-- An empty last item is not an annex. -/
theorem annex_empty {witness : List (List UInt8)} (last : witness.getLast? = some []) :
    annex? witness = none := by
  simp [annex?, last]

/-- The first byte decides whether the last item is an annex. -/
theorem annex_item {witness : List (List UInt8)} {bytes : List UInt8} (two : 2 ≤ witness.length)
    (last : witness.getLast? = some bytes) (some' : 0 < bytes.length) :
    annex? witness = if bytes[0] = annexTag then some bytes else none := by
  cases bytes with
  | nil => simp at some'
  | cons b rest => simp [annex?, two, last]

end BtcLean.Impl.ISA.Taproot
