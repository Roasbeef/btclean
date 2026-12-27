import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # Copies of outpoints on x86-64

  Go copies the 36 bytes of an outpoint with three moves of 16 bytes. The last two overlap.

  Checked claims:
  * `low_half` and `high_half`: the two halves of a loaded word.

  The tactic `copy_halves` proves that a part of the frame is a copy, and `copy_outpoint` proves
  that a copy of an outpoint is the same key.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The lower half of a loaded word. -/
theorem low_half (m : Memory) (a : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (readLE m a 8 >>> 0)) = readLE m a 4 := by
  simp only [readLE]
  bv_decide

/-- The upper half of a loaded word. -/
theorem high_half (m : Memory) (a : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (readLE m a 8 >>> 32)) = readLE m (a + 4#64) 4 := by
  simp only [readLE, BitVec.add_assoc, BitVec.reduceAdd]
  bv_decide

/-- Prove that this number of words of four bytes in the frame are copies of other words. -/
macro "copy_halves " n:num : tactic => `(tactic| (
  refine RV64.Go.copy_halves (n := $n) fun k lt => ?_
  interval_cases k <;>
    simp only [Nat.reduceMul, BitVec.add_assoc, BitVec.add_zero, addLiterals, readMemory, low_half,
      high_half]))

/-- Prove that the 36 bytes in the frame are a copy of another outpoint. -/
macro (name := copyOutpoint) "copy_outpoint" : tactic => `(tactic| (
  refine RV64.Go.keyAt_copy ?_
  copy_halves 9))

end BtcLean.Impl.ISA.X86.Go
