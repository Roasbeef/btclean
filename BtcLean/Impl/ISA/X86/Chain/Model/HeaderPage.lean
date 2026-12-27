import BtcLean.Impl.ISA.X86.Chain.Model.ChainFields
import BtcLean.Impl.ISA.X86.Chain.Model.Saving

/-!
  # A page that only knows the genesis block on x86-64

  This module writes down the objects that btcd has before the first header
  arrives. The BlockChain is an input. Its last two words, the block index, the
  view and the maps can change. So they lie together on a page behind the inputs.
  The binary for x86-64 has the methods of the database at another address than the
  one for RV64.

  Checked claims:
  * `holds_page`: the bytes of the page have the block index, the view and the
    two maps.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Chain.Model (Holds le le_length)
open BtcLean.Impl.ISA.RV64.Go (Given keyAt)
open BtcLean.Consensus

variable {S : Given} {a b : Nat}

/-- The page behind the BlockChain at `b`. It starts with two words for a
checkpoint. The index is at `b + 256` and the view at `b + 320`. The map of the
index has one entry for the block with the hash `h`, whose node is at `a`. The set
of the changed nodes is empty. -/
def pageBytes (b a : Nat) (h : Hash256) : List (BitVec 8) :=
  le 8 0 ++ (le 8 0 ++ (le 8 databaseTable.toNat ++ (le 8 0 ++ (le 8 0 ++ (le 4 0 ++ (le 12 0 ++
    (le 4 0 ++ (le 4 0 ++ (le 8 (b + 352) ++ (le 8 (b + 416) ++ (le 4 0 ++ (le 4 0 ++
      (le 8 (b + 424) ++ (le 8 1 ++ (le 8 1 ++ (le 8 (b + 368) ++ (le 8 0 ++
        (h.bytes.map UInt8.toBitVec ++ (le 8 0 ++ (le 8 a ++ (le 8 0 ++ le 8 a)))))))))))))))))))))

/-- Its size. -/
theorem pageBytes_length (b a : Nat) (h : Hash256) : (pageBytes b a h).length = 192 := by
  simp [pageBytes, h.length_val]

/-- What the bytes of the page say. -/
structure PageFields (S : Given) (b : Word) (a : Word) (h : Hash256) : Prop where
  /-- No checkpoint is known. -/
  zeros : readLE S.start (b + 240#64) 8 = 0#64 ∧ readLE S.start (b + 248#64) 8 = 0#64
  /-- The index has a database of the package `ffldb`. -/
  table : readLE S.start (b + 256#64) 8 = databaseTable
  /-- The lock of the index is free. -/
  lock : readLE S.start (b + 280#64) 4 = 0#64 ∧ readLE S.start (b + 296#64) 4 = 0#64 ∧
    readLE S.start (b + 300#64) 4 = 0#64
  /-- The map. -/
  map : readLE S.start (b + 304#64) 8 = b + 352#64
  /-- The set. -/
  set : readLE S.start (b + 312#64) 8 = b + 416#64
  /-- The lock of the view is free. -/
  free : readLE S.start (b + 320#64) 4 = 0#64
  /-- The array of the view. -/
  array : readLE S.start (b + 328#64) 8 = b + 424#64
  /-- It has one element. -/
  size : readLE S.start (b + 336#64) 8 = 1#64 ∧ readLE S.start (b + 344#64) 8 = 1#64
  /-- The map has one entry. -/
  first : readLE S.start (b + 352#64) 8 = b + 368#64 ∧ readLE S.start (b + 360#64) 8 = 0#64
  /-- Its key. -/
  key : keyAt S.start (b + 368#64) 32 = h.bytes.map UInt8.toBitVec
  /-- It is the last entry. -/
  last : readLE S.start (b + 400#64) 8 = 0#64
  /-- The node. -/
  value : readLE S.start (b + 408#64) 8 = a
  /-- The set is empty. -/
  none : readLE S.start (b + 416#64) 8 = 0#64
  /-- The view has the node, too. -/
  node : readLE S.start (b + 424#64) 8 = a

/-- The bytes give these fields. -/
theorem holds_page {h : Hash256} (at_ : Holds S (b + 240) (pageBytes b a h)) (low : a < 2 ^ 63) :
    PageFields S (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) h := by
  have room := at_.1
  rw [pageBytes_length] at room
  have h1 := at_.right
  have h2 := h1.right
  have h3 := h2.right.right.right
  have h4 := h3.right.right
  have h5 := h4.right
  have h6 := h5.right
  have h7 := h6.right
  have h8 := h7.right
  have h9 := h8.right.right
  have h10 := h9.right
  have h11 := h10.right
  have h12 := h11.right
  have h13 := h12.right
  have h14 := h13.right
  have h15 := h14.right
  have h16 := h15.right
  have h17 := h16.right
  have h18 := h17.right
  have size : (h.bytes.map UInt8.toBitVec).length = 32 := by simp [h.length_val]
  simp only [le_length, size, Nat.add_assoc, Nat.reduceAdd]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [← BitVec.ofNat_add]
  · exact at_.left.number (by decide) (by decide)
  · exact h1.left.number (by decide) (by decide)
  · exact h2.left.number (by decide) (by decide)
  · exact h3.left.number (by decide) (by decide)
  · exact h4.left.number (by decide) (by decide)
  · exact h5.left.number (by decide) (by decide)
  · exact h6.left.number (by decide) (by omega)
  · exact h7.left.number (by decide) (by omega)
  · exact h8.left.number (by decide) (by decide)
  · exact h9.left.number (by decide) (by omega)
  · exact h10.left.number (by decide) (by decide)
  · exact h11.left.number (by decide) (by decide)
  · exact h12.left.number (by decide) (by omega)
  · exact h13.left.number (by decide) (by decide)
  · refine List.ext_getElem (by simp [keyAt, h.length_val]) fun j one two => ?_
    have := (h14.left.2 j two).2
    rw [BitVec.ofNat_add] at this
    simpa only [keyAt, List.getElem_map, List.getElem_range] using this
  · exact h15.left.number (by decide) (by decide)
  · exact h16.left.number (by decide) (by omega)
  · exact h17.left.number (by decide) (by decide)
  · exact h18.number (by decide) (by omega)

end BtcLean.Impl.ISA.X86.Chain.Model
