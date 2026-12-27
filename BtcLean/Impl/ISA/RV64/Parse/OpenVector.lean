import BtcLean.Impl.ISA.RV64.Parse.MadeRows
import BtcLean.Impl.ISA.RV64.Parse.RowBlock

/-!
  # A finished vector with its block on RV64

  `Made` hides where the block of a vector is. The transaction reader writes
  to the block of the inputs once more, when it reads the witnesses, so it
  needs the block itself.

  Checked claims:
  * `OpenVector.made`: the vector is finished.
  * `OpenVector.blank`, `OpenVector.zeros`: an empty vector is a header of zeros.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Chain Wide

/-- The vector with the header at `h` has its records in a block at `d`, which
was not in use in the memory `m`. -/
structure OpenVector {p : Permissions} {α : Type} (H : Heap (Data p)) (L : RowLayout α) (m : Memory)
    (h d : Word) (xs : List α) (heap : Memory) : Prop where
  /-- The start of the records. -/
  first : readLE heap h 8 = d
  /-- The end of the records. -/
  last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (L.step * xs.length)
  /-- The end of the block. -/
  stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (L.step * xs.length)
  /-- The block. -/
  block : RowBlock H m d (L.step * xs.length) heap
  /-- The records. -/
  rows : AllMade H L (Far H m d (L.step * xs.length)) d xs heap

variable {p : Permissions} {α : Type} {H : Heap (Data p)} {L : RowLayout α} {m heap out : Memory}
  {h d : Word} {xs : List α} {S : List (Word × Nat)} {c : Nat}

/-- The vector is finished. -/
theorem OpenVector.made (s : OpenVector H L m h d xs heap) (eight : L.step % 8 = 0) :
    Made H (vectorLayout L) (H.taken m) h xs heap :=
  made_vector eight s.first s.last (s.rows.away fun _ own => .inl own) s.block.low
    s.block.owned.toShown s.block.taken s.block.fresh

/-- A header of zeros is an empty vector. -/
theorem OpenVector.blank (first : readLE heap h 8 = 0#64) (last : readLE heap (h + 8#64) 8 = 0#64)
    (stop : readLE heap (h + 16#64) 8 = 0#64) : OpenVector H L m h 0#64 [] heap :=
  ⟨first, by simpa using last, by simpa using stop, .empty, .nil⟩

/-- An empty vector has a header of zeros. -/
theorem OpenVector.zeros (s : OpenVector H L m h d [] heap) : readLE heap h 8 = 0#64 ∧
    readLE heap (h + 8#64) 8 = 0#64 ∧ readLE heap (h + 16#64) 8 = 0#64 := by
  have zero : d = 0#64 := by
    rcases s.block.live with ⟨_, zero⟩ | ⟨pos, _⟩
    · exact zero
    · simp at pos
  subst zero
  exact ⟨s.first, by simpa using s.last, by simpa using s.stop⟩

end BtcLean.Impl.ISA.RV64.Parse
