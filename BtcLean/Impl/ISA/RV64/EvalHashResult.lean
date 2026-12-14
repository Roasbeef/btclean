import BtcLean.Impl.ISA.RV64.EvalHashPublish

/-!
  # The completed RV64 hash vector

  The first zero store and the tail fill are separated by two
  pointer stores. The caller reloads the opcode before publishing
  the end pointer.

  Checked claims:
  * The saved opcode survives both parts of the fill.
  * The three fields point to exactly 20 zero bytes.
  * All reads outside the header and payload are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Hash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Tokenizer (word)

variable {buf sp a : Word} {n : Nat}

/-- The resolved memset clears all bytes following the first. -/
def filled (m : Memory) (sp buf : Word) : Memory :=
  storeLE 19 (prepare m sp buf) (buf + 1#64) 0

/-- The caller records the live end after memset returns. -/
def published (m : Memory) (sp buf : Word) : Memory :=
  store64 (filled m sp buf) (sp + 824#64) (buf + 20)

/-- Only the temporary header and the result buffer can have changed
when memset returns. -/
theorem filledOutside (m : Memory) (temp : DisjointRead (sp + 816#64) 24 a n)
    (gap : DisjointRead buf 20 a n) : readLE (filled m sp buf) a n = readLE m a n := by
  have start := temp.storeField 0 8 (by decide)
  have cap := temp.storeField 16 8 (by decide)
  have head := gap.storeField 0 1 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at start cap head
  rw [filled, (gap.storeField 1 19 (by decide)).read_store,
    prepare, cap.read_store, start.read_store, head.read_store]

/-- A saved opcode outside the buffer survives until the branch chain. -/
theorem savedOp (m : Memory) (gap : DisjointRead buf 20 sp 1744) :
    readLE (filled m sp buf) (sp + 204) 4 = readLE m (sp + 204) 4 :=
  filledOutside m (DisjointRead.atOffsets sp (by decide)) (gap.field 204 4 (by decide))

/-- Publishing the end pointer still preserves every read outside
the same two regions. -/
theorem outside (m : Memory) (temp : DisjointRead (sp + 816#64) 24 a n)
    (gap : DisjointRead buf 20 a n) : readLE (published m sp buf) a n = readLE m a n := by
  have stop := temp.storeField 8 8 (by decide)
  rw [BitVec.add_assoc] at stop
  exact (stop.read_store _ _).trans (filledOutside m temp gap)

/-- The result buffer starts at buf, with size and capacity both 20. -/
theorem header (m : Memory) (gap : DisjointRead buf 20 sp 1744) :
    Output.Header (published m sp buf) (sp + 816#64) buf (buf + 20) (buf + 20) := by
  have first := (gap.field 816 8 (by decide)).storeField 1 19 (by decide)
  have last := (gap.field 832 8 (by decide)).storeField 1 19 (by decide)
  simp (disch := decide) only [Output.Header, published, filled, BitVec.add_assoc,
    BitVec.reduceAdd, store64, DisjointRead.read_field, first.read_store, last.read_store,
    prepare, Scan.read_eight, and_self]

/-- Every result byte is zero before the SHA-256 context is initialized. -/
theorem zero (m : Memory) (gap : DisjointRead buf 20 sp 1744) (i : Nat) (lt : i < 20) :
    published m sp buf (buf + word i) = 0 := by
  have away (j : Word) (h : j.toNat + 8 ≤ 1744) (heap : Memory) (v : Word) :
      store64 heap (sp + j) v (buf + word i) = heap (buf + word i) := by
    have disjoint := gap.flip.storeField j.toNat 8 h i lt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at disjoint
    exact ite_eq_right (not_lt.mpr disjoint)
  rw [published, away 824#64 (by decide), filled]
  by_cases head : i = 0
  · have first : prepare m sp buf (buf + word i) = 0 := by
      rw [prepare, away 832#64 (by decide), away 816#64 (by decide), head]
      simp [storeLE, word]
    simp [storeLE, first]
  have hit : (buf + word i - (buf + 1#64)).toNat < 19 := by
    rw [← BitVec.sub_sub, BitVec.add_comm buf, BitVec.add_sub_cancel]
    simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [storeLE, ite_eq_left hit]
  simp

end BtcLean.Impl.ISA.RV64.Eval.Hash
