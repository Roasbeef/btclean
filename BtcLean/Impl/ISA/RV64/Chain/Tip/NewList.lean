import BtcLean.Impl.ISA.RV64.Chain.Tip.TipPlace
import BtcLean.Impl.ISA.RV64.Chain.Tip.TraceAt

/-!
  # The list of connected blocks on its way to a larger block

  If the list is full, `ConnectTip` requests a block with twice the size, stores a new empty record
  in it, copies the old records and returns the old block.

  Checked claims:
  * `three_words`: the reads of three words that the program has stored in a row.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The registers while the program copies the records from the block at `a` to that at `s`. -/
def GrowRegs (T : TipPlace) (cell : Word) (r : Nat → Word) (a s g : Word) (o : Nat)
    (u : Nat → Word) : Prop :=
  u 2 = r 2 - 1760#64 ∧ u 9 = g ∧ u 11 = a + BitVec.ofNat 64 (24 * o) ∧
    u 18 = a + BitVec.ofNat 64 (24 * o) ∧ u 19 = s ∧ u 20 = s + BitVec.ofNat 64 (48 * o) ∧
      u 21 = a ∧ u 23 = T.trace ∧ u 25 = cell ∧ Keeps [3, 4] u r

/-- The program has a new block at `s`, and there is a new empty record. -/
structure NewList (p : Permissions) (H : Heap (Data p)) (T : TipPlace) (a s : Word)
    (o : Nat) (vs : List Word) (heap : Memory) : Prop where
  /-- The block is not at the address zero. -/
  real : s ≠ 0#64
  /-- The program may use it. -/
  own : Owned p.readable p.writable 16 (s, 48 * o)
  /-- It is in use. -/
  live : H.block heap s (48 * o)
  /-- It is apart from the list. -/
  gap : Apart (s, 48 * o) (T.trace, 24)
  /-- It is apart from the old block. -/
  off : Apart (s, 48 * o) (a, 24 * o)
  /-- The old list. -/
  old : EntryVector p H T.trace a (3 * o) vs heap
  /-- The new record has three words. -/
  one : readLE heap (s + BitVec.ofNat 64 (24 * o)) 8 = 0#64
  /-- The second word. -/
  two : readLE heap (s + BitVec.ofNat 64 (24 * o) + 8#64) 8 = 0#64
  /-- The third word. -/
  three : readLE heap (s + BitVec.ofNat 64 (24 * o) + 16#64) 8 = 0#64

/-- A store at a later offset keeps the eight bytes at an earlier one. -/
private theorem keeps_before (m : Memory) (a v : Word) {i j : Nat} (first : i + 8 ≤ j)
    (small : j < 2 ^ 32) :
    readLE (Btcd.RiscV.storeLE 8 m (a + BitVec.ofNat 64 j) v) (a + BitVec.ofNat 64 i) 8 =
      readLE m (a + BitVec.ofNat 64 i) 8 := by
  refine Btcd.RiscV.DisjointRead.read_store (fun k less => ?_) m v
  rw [BitVec.add_assoc, add_sub_add_left_eq_sub, ← BitVec.ofNat_add, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Three words in a row, after they have been stored. -/
theorem three_words (m : Memory) (a x y z : Word) :
    let one := Btcd.RiscV.storeLE 8 m a x
    let two := Btcd.RiscV.storeLE 8 one (a + 8#64) y
    readLE (Btcd.RiscV.storeLE 8 two (a + 16#64) z) a 8 = x ∧
      readLE (Btcd.RiscV.storeLE 8 two (a + 16#64) z) (a + 8#64) 8 = y ∧
        readLE (Btcd.RiscV.storeLE 8 two (a + 16#64) z) (a + 16#64) 8 = z := by
  intro one two
  have zero : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have first := keeps_before one a y (i := 0) (j := 8) (by decide) (by decide)
  have second := keeps_before two a z (i := 0) (j := 16) (by decide) (by decide)
  have third := keeps_before two a z (i := 8) (j := 16) (by decide) (by decide)
  rw [zero] at first second
  exact ⟨second.trans (first.trans (Btcd.RiscV.readLE_store64 _ _ _)),
    third.trans (Btcd.RiscV.readLE_store64 _ _ _), Btcd.RiscV.readLE_store64 _ _ _⟩

end BtcLean.Impl.ISA.RV64.Chain
