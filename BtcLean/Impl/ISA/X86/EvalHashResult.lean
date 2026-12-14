import BtcLean.Impl.ISA.X86.EvalHashPublish

/-!
  # The initialized x86-64 digest buffer

  The loop writes overlapping words, so the content claim covers
  every byte of the result. The other stores address only the
  result header.

  Checked claims:
  * The vector has size and capacity twenty and all bytes are zero.
  * Reads outside those two ranges are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {a buf : Word} {n : Nat}

/-- The middle store keeps the original saved register word. -/
theorem reload (m : Memory) (gap : DisjointRead buf 20 sp 1848) :
    readLE (initial m sp buf) (sp + 160#64) 8 = readLE (filled m sp buf) (sp + 160#64) 8 :=
  (((gap.storeField 8 8 (by decide)).field 160 8 (by decide)).read_store _ _).symm

/-- The fill reads still see the saved opcode. -/
theorem savedOp (m : Memory) (gap : DisjointRead buf 20 sp 1848) :
    readLE (filled m sp buf) (sp + 180#64) 4 = readLE m (sp + 180#64) 4 := by
  have avoid := gap.field 180 4 (by decide)
  have head := avoid.storeField 0 1 (by decide)
  rw [BitVec.add_zero] at head
  rw [filled, (avoid.storeField 8 8 (by decide)).read_store, initial,
    (avoid.storeField 12 8 (by decide)).read_store, (avoid.storeField 1 8 (by decide)).read_store]
  simp (disch := decide) only [DisjointRead.read_field, head.read_store]

/-- The vector and all result bytes are the only modified storage. -/
theorem outside (m : Memory) (temp : DisjointRead (sp + 960#64) 24 a n)
    (gap : DisjointRead buf 20 a n) : readLE (published m sp buf) a n = readLE m a n := by
  have endPtr := temp.storeField 8 8 (by decide)
  have start := temp.storeField 0 8 (by decide)
  have cap := temp.storeField 16 8 (by decide)
  have head := gap.storeField 0 1 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at start endPtr cap head
  rw [published, endPtr.read_store, filled, (gap.storeField 8 8 (by decide)).read_store,
    initial, (gap.storeField 12 8 (by decide)).read_store,
    (gap.storeField 1 8 (by decide)).read_store,
    cap.read_store, start.read_store, head.read_store]

/-- The new storage is full with both end pointers set to the
address immediately after the last byte. -/
theorem header (m : Memory) (gap : DisjointRead buf 20 sp 1848) :
    Output.Header (published m sp buf) (sp + 960#64) buf (buf + 20) (buf + 20) := by
  simp only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd, published]
  have keep {off : Nat} (ok : off + 8 ≤ 1848) :
      readLE (filled m sp buf) (sp + word off) 8 =
        readLE (storeLE 8 (storeLE 8 (storeLE 1 m buf 0) (sp + 960#64) buf)
          (sp + 976#64) (buf + 20)) (sp + word off) 8 := by
    simp only [word]
    have out := gap.field off 8 ok
    rw [filled, (out.storeField 8 8 (by decide)).read_store,
      initial, (out.storeField 12 8 (by decide)).read_store,
      (out.storeField 1 8 (by decide)).read_store]
  have first := keep (off := 960) (by decide)
  have last := keep (off := 976) (by decide)
  simp only [word] at first last
  simp (disch := decide) only [DisjointRead.read_field, first, last, Scan.read_eight, and_self]

private theorem zeroAt (m : Memory) (i offset : Nat) (_hi : i < 20) (lo : offset ≤ i)
    (fits : i < offset + 8) :
    storeLE 8 m (buf + word offset) 0 (buf + word i) = 0 := by
  have hit : (buf + word i - (buf + word offset)).toNat < 8 := by
    rw [← BitVec.sub_sub, BitVec.add_comm buf, BitVec.add_sub_cancel]
    simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [storeLE, ite_eq_left hit]
  simp

/-- The complete result buffer is zero before SHA-256 begins. -/
theorem zero (m : Memory) (gap : DisjointRead buf 20 sp 1848) (i : Nat) (lt : i < 20) :
    published m sp buf (buf + word i) = 0 := by
  have away (j : Nat) (h : j + 8 ≤ 1848) (heap : Memory) (v : Word) :
      storeLE 8 heap (sp + word j) v (buf + word i) = heap (buf + word i) :=
    ite_eq_right (not_lt.mpr (gap.flip.storeField j 8 h i lt))
  have keep (a : Word) (heap : Memory) (h : heap (buf + word i) = 0) :
      storeLE 8 heap a 0 (buf + word i) = 0 := by simp [storeLE, h]
  rw [published, away 968 (by decide), filled]
  by_cases tail : 16 ≤ i
  · apply keep
    exact zeroAt _ i 12 lt (by omega) (by omega)
  by_cases mid : 8 ≤ i
  · exact zeroAt _ i 8 lt mid (by omega)
  apply keep
  rw [initial]
  apply keep
  by_cases head : 1 ≤ i
  · exact zeroAt _ i 1 lt head (by omega)
  apply keep
  rw [away 976 (by decide), away 960 (by decide), show i = 0 from by omega]
  simp [storeLE, word]

end BtcLean.Impl.ISA.X86.Eval.Hash
