import BtcLean.Impl.ISA.X86.EvalPubKeyDerCopy
import BtcLean.Impl.ISA.Spend.TxCopyOutputMemory

/-!
  # Readback for the two x86-64 DER field copies

  Both copies write the first and last words, then a loop fills
  offsets eight, sixteen and twenty-four. Every read observes the
  original signature because the local destination is separate.

  Checked claims:
  * The stores leave all reads outside the one field unchanged.
  * Each of the 32 output bytes equals its original source byte.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

variable {src dst : Word} {m : Memory}

/-- The three loop stores use the memory resulting from each prior store. -/
def middle (m : Memory) (src dst : Word) : Memory :=
  let a := storeLE 8 m (dst + 8) (readLE m (src + 8) 8)
  let b := storeLE 8 a (dst + 16) (readLE a (src + 16) 8)
  storeLE 8 b (dst + 24) (readLE b (src + 24) 8)

/-- The two outer stores precede the three loop iterations. -/
def fieldBytes (m : Memory) (src dst : Word) : Memory :=
  middle (ends m src (src + 24) dst) src dst

/-- The five stores change only the indicated 32-byte field. -/
theorem fieldBytes_frame : Framed m (fieldBytes m src dst) dst 32 := by
  unfold fieldBytes middle ends
  iterate 4 apply Framed.write (by decide)
  intro a n away
  have low : DisjointRead dst 8 a n := by simpa using away.storeField 0 8 (by decide)
  exact low.read_store ..

private theorem simple (gap : DisjointRead dst 32 src 32) :
    fieldBytes m src dst =
      storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m dst (readLE m src 8))
        (dst + 24) (readLE m (src + 24) 8))
        (dst + 8) (readLE m (src + 8) 8))
        (dst + 16) (readLE m (src + 16) 8))
        (dst + 24) (readLE m (src + 24) 8) := by
  let lo := storeLE 8 m dst (readLE m src 8)
  have low : Framed m lo dst 32 := by
    intro a n away
    have ok : DisjointRead dst 8 a n := by simpa using away.storeField 0 8 (by decide)
    exact ok.read_store ..
  have high : Framed m (storeLE 8 lo (dst + 24) (readLE m (src + 24) 8)) dst 32 :=
    Framed.write (by decide) low
  have a := high.write (off := 8) (width := 8) (v := readLE m (src + 8) 8) (by decide)
  have b := a.write (off := 16) (width := 8) (v := readLE m (src + 16) 8) (by decide)
  have last : DisjointRead dst 32 (src + 24) 8 := gap.field 24 8 (by decide)
  have next : DisjointRead dst 32 (src + 8) 8 := gap.field 8 8 (by decide)
  have mid : DisjointRead dst 32 (src + 16) 8 := gap.field 16 8 (by decide)
  dsimp only [fieldBytes, middle, ends]
  unfold lo at low high a b
  rw [low _ _ last, high _ _ next, a _ _ mid, b _ _ last]

/-- With a separate source, all 32 bytes equal the corresponding input bytes. -/
theorem fieldBytes_read (gap : DisjointRead dst 32 src 32) {j : Nat} (lt : j < 32) :
    fieldBytes m src dst (dst + word j) = m (src + word j) := by
  apply Spend.TxCopy.cloneBytes (n := 4) _ lt
  intro k hk
  rw [simple gap, show storeLE 8 m dst = storeLE 8 m (dst + 0) by simp]
  interval_cases k <;> simp (disch := decide) only [word, Nat.reduceMul, BitVec.ofNat_eq_ofNat,
    DisjointRead.read_field, Scan.read_eight]
  simp

end BtcLean.Impl.ISA.X86.Eval.PubKey
