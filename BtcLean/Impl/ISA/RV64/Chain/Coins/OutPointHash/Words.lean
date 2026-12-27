import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Constant

/-!
# Words that the hash of an outpoint loads

The function copies the hash of a transaction byte by byte into its frame and loads the bytes as
words. It takes the start words of SipHash from the read-only data of the binary.

Checked claims:

* `read_ones`: eight bytes that a program copies one by one are a copied word.
* `HashStart.words`: the four start words in the read-only data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions}

/-- A byte keeps its value when a program cuts it off and extends it. -/
theorem byte_again (m : Memory) (a : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (readLE m a 1 >>> 0)) = readLE m a 1 := by
  simp [readLE]

/-- Eight copied bytes are a copied word. -/
theorem read_ones {m heap : Memory} {a b : Word} (h0 : readLE heap a 1 = readLE m b 1)
    (h1 : readLE heap (a + 1#64) 1 = readLE m (b + 1#64) 1)
    (h2 : readLE heap (a + 2#64) 1 = readLE m (b + 2#64) 1)
    (h3 : readLE heap (a + 3#64) 1 = readLE m (b + 3#64) 1)
    (h4 : readLE heap (a + 4#64) 1 = readLE m (b + 4#64) 1)
    (h5 : readLE heap (a + 5#64) 1 = readLE m (b + 5#64) 1)
    (h6 : readLE heap (a + 6#64) 1 = readLE m (b + 6#64) 1)
    (h7 : readLE heap (a + 7#64) 1 = readLE m (b + 7#64) 1) :
    readLE heap a 8 = readLE m b 8 := by
  have one {x y : Word} (same : readLE heap x 1 = readLE m y 1) : heap x = m y := by
    have := congrArg (BitVec.setWidth 8) same
    simpa [readLE] using this
  refine read_copied fun i lt => ?_
  have all : ∀ i < 8, heap (a + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i) := by
    intro i lt
    interval_cases i
    · simpa using one h0
    · exact one h1
    · exact one h2
    · exact one h3
    · exact one h4
    · exact one h5
    · exact one h6
    · exact one h7
  exact all i lt

/-- The start words of SipHash in the read-only data. -/
abbrev HashStart (p : Permissions) (m : Memory) : Prop :=
  Constant p coreRV64HashStartBase coreRV64HashStart m

/-- The four words. -/
theorem HashStart.words {m : Memory} (h : HashStart p m) :
    Shown p.readable 8 (10166992#64, 32) ∧ Fixed p.writable (10166992#64, 32) ∧
      readLE m 10166992#64 8 = 0x736f6d6570736575#64 ∧
      readLE m 10167000#64 8 = 0x646f72616e646f6d#64 ∧
      readLE m 10167008#64 8 = 0x6c7967656e657261#64 ∧
      readLE m 10167016#64 8 = 0x7465646279746573#64 := by
  obtain ⟨⟨shown, fixed⟩, bytes⟩ := h
  have size : coreRV64HashStart.size = 32 := by decide
  have read (i : Nat) (le : i + 8 ≤ 32) := read_image bytes (by decide) i 8 (by omega)
  refine ⟨shown, fixed, ?_, ?_, ?_, ?_⟩
  · exact (read 0 (by decide)).trans (by decide)
  · exact (read 8 (by decide)).trans (by decide)
  · exact (read 16 (by decide)).trans (by decide)
  · exact (read 24 (by decide)).trans (by decide)

end BtcLean.Impl.ISA.RV64.Chain
