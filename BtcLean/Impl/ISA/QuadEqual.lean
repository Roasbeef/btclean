import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.Slices

/-!
  # Comparing 32 bytes in four words

  Compiled code compares two hashes one word at a time.

  Checked claims:
  * Four equal words mean that all 32 bytes are equal.
  * So do two zero results of code that joins the differences.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m q : Memory} {a b : Word}

/-- Equal bytes give equal words. -/
private theorem read_congr {n : Nat} (same : ∀ i < n, m (a + word i) = q (b + word i)) :
    readLE m a n = readLE q b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have last := same n (by omega)
    rw [readLE, readLE, ih fun i lt => same i (by omega)]
    exact congrArg (fun v : BitVec 8 => readLE q b n ||| v.zeroExtend 64 <<< (8 * n)) last

/-- Two hashes are equal if and only if their four words are. -/
theorem argument_quad : ShaReply.argument m a 32 = ShaReply.argument q b 32 ↔
    ∀ i < 4, readLE m (a + word (8 * i)) 8 = readLE q (b + word (8 * i)) 8 := by
  have place (a : Word) (i j : Nat) : a + word (8 * i) + word j = a + word (8 * i + j) := by
    rw [BitVec.add_assoc]
    exact congrArg (a + ·) (BitVec.ofNat_add _ _).symm
  constructor
  · intro same i lt
    refine read_congr fun j small => ?_
    rw [place, place]
    have inside : 8 * i + j < (ShaReply.argument q b (word 32)).length := by
      rw [slice_length q b (by decide)]
      omega
    exact (slice_byte (n := 32) same inside).trans (slice_byte (n := 32) rfl inside).symm
  · intro same
    refine slice_congr (n := 32) (by decide) fun j lt => ?_
    have split : 8 * (j / 8) + j % 8 = j := Nat.div_add_mod _ _
    have left := readLE_byte m (a + word (8 * (j / 8))) (w := 8) (i := j % 8) le_rfl (by omega)
    have right := readLE_byte q (b + word (8 * (j / 8))) (w := 8) (i := j % 8) le_rfl (by omega)
    rw [place, split] at left right
    rw [← left, ← right, same _ (by omega)]

/-- Code that joins the differences of the words tests two of them at once. -/
theorem argument_xor
    (low : readLE m (a + 8#64) 8 ^^^ readLE m (b + 8#64) 8 ||| readLE m a 8 ^^^ readLE m b 8 = 0)
    (high : readLE m (a + 24#64) 8 ^^^ readLE m (b + 24#64) 8 |||
      readLE m (a + 16#64) 8 ^^^ readLE m (b + 16#64) 8 = 0) :
    ShaReply.argument m a 32 = ShaReply.argument m b 32 := by
  have both {x y z w : Word} (h : x ^^^ y ||| z ^^^ w = 0) : x = y ∧ z = w := by
    constructor <;> bv_decide
  refine argument_quad.mpr fun i lt => ?_
  have zero (x : Word) : x + word (8 * 0) = x := BitVec.add_zero x
  interval_cases i
  · rw [zero, zero]; exact (both low).2
  · exact (both low).1
  · exact (both high).2
  · exact (both high).1

end BtcLean.Impl.ISA
