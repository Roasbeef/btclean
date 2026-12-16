import BtcLean.Impl.ISA.RV64.ExecuteSigningEncodeCall
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # The transaction encoder call frame

  Checked claims:
  * The method spill retains all four low argument bytes.
  * Both links and both writer words survive the callback stores.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The three argument saves leave every read outside the callback frame intact. -/
theorem encodeSaved_frame (m : Memory) (sp link table ptr : Word) :
    Scan.Framed m (encodeSaved m sp link table ptr) sp 88 := by
  intro a n gap
  erw [encodeSaved, (gap.storeField 72 8 (by decide)).read_store,
    (gap.storeField 80 8 (by decide)).read_store,
    (show DisjointRead sp 8 _ _ from by simpa using gap.storeField 0 8 (by decide)).read_store]

/-- The callback stores the low four bytes of its captured signing method. -/
def encodeHeap (m : Memory) (sp link table ptr tag : Word) : Memory :=
  storeLE 4 (encodeSaved m sp link table ptr) (sp + 56) tag

/-- The final four-byte spill stays inside the same 88-byte frame. -/
theorem encodeHeap_frame (m : Memory) (sp link table ptr tag : Word) :
    Scan.Framed m (encodeHeap m sp link table ptr tag) sp 88 := by
  intro a n gap
  erw [encodeHeap, (gap.storeField 56 4 (by decide)).read_store]
  exact encodeSaved_frame m sp link table ptr a n gap

/-- The two nested links and argument words occupy disjoint slots.
The driver link immediately before the writer words is unchanged. -/
theorem encodeHeap_fields (m : Memory) (sp link table ptr tag : Word) :
    let heap := encodeHeap m sp link table ptr tag
    readLE heap sp 8 = link ∧ (readLE heap (sp + 56) 4).truncate 32 = tag.truncate 32 ∧
    readLE heap (sp + 64) 8 = readLE m (sp + 64) 8 ∧ readLE heap (sp + 72) 8 = table ∧
    readLE heap (sp + 80) 8 = ptr := by
  dsimp only [encodeHeap, encodeSaved]
  refine ⟨?_, readLE_store32 .., ?_, ?_, ?_⟩
  · conv => lhs; arg 2; rw [← BitVec.add_zero sp]
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    simpa using readLE_store64 m sp link
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    conv => lhs; arg 1; arg 3; rw [← BitVec.add_zero sp]
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), readLE_store64]
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide), readLE_store64]

end BtcLean.Impl.ISA.RV64.Execute
