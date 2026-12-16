import BtcLean.Impl.ISA.X86.EvalPubKeyDerInput
import BtcLean.Impl.ISA.X86.EvalPubKeyDerField

/-!
  # The x86-64 compact parser's populated input

  Each integer occupies its own 32-byte half of a local buffer.
  A single separation condition keeps the original signature
  readable throughout both copies.

  Checked claims:
  * The second field's leading byte is unchanged after the first copy.
  * The buffer contains precisely the first field followed by the second.
  * Every read outside the 64-byte buffer retains its original value.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse (Pair32)

variable {m : Memory} {data sp : Word} {body a b : List UInt8}

/-- The complete buffer consists of two sequential field copies. -/
def pairBuffer (m : Memory) (data sp : Word) : Memory :=
  fieldBytes (fieldBytes m (data + 4) sp) (data + 38) (sp + 32)

/-- Neither field copy changes any disjoint read. -/
theorem pairBuffer_frame : Scan.Framed m (pairBuffer m data sp) sp 64 := by
  intro p n away
  have low : DisjointRead sp 32 p n := by simpa using away.storeField 0 32 (by decide)
  exact (fieldBytes_frame _ _ (away.storeField 32 32 (by decide))).trans
    (fieldBytes_frame _ _ low)

private theorem lowGap (gap : DisjointRead sp 64 data 70) :
    DisjointRead sp 32 data 70 := by
  simpa using gap.storeField 0 32 (by decide)

/-- The first copy leaves the leading byte of the second field nonzero. -/
theorem PairInput.afterFirst (h : PairInput m data a b) (gap : DisjointRead sp 64 data 70) :
    fieldBytes m (data + 4) sp (data + 38) ≠ 0 := by
  have eq := fieldBytes_frame (m := m) (src := data + 4) |>.byte
    (i := 38) (lowGap gap) (by decide)
  exact eq.symm ▸ h.leading.2

/-- The two local copies hold the compact parser's exact input, in order. -/
theorem PairInput.buffer (h : PairInput m data a b) (pair : Pair32 body a b)
    (gap : DisjointRead sp 64 data 70) : FieldAt (pairBuffer m data sp) sp (a ++ b) := by
  have low := lowGap gap
  have high := gap.storeField 32 32 (by decide)
  have halves : DisjointRead (sp + 32) 32 sp 32 := by
    simpa using DisjointRead.atOffsets sp (dst := 32) (src := 0)
      (width := 32) (count := 32) (by decide)
  apply FieldAt.append.mpr
  rw [pair.1]
  constructor
  · intro j hj
    have bound : j < 32 := hj.trans_eq pair.1
    exact (fieldBytes_frame.byte halves bound).trans
      ((fieldBytes_read (low.field 4 32 (by decide)) bound).trans (h.left j hj))
  intro j hj
  have bound : j < 32 := hj.trans_eq pair.2.1
  exact (fieldBytes_read (high.field 38 32 (by decide)) bound).trans
    ((fieldBytes_frame.byte (low.field 38 32 (by decide)) bound).trans (h.right j hj))

end BtcLean.Impl.ISA.X86.Eval.PubKey
