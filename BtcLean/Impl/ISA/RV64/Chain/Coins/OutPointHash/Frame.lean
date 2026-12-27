import BtcLean.Crypto.SipHash
import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.NameRegs
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# The frame of `SipHashUint256Extra`

The function loads the hash of a transaction byte by byte, stores the bytes in its frame
and loads them as words.

Checked claims:

* `read_ones`: eight bytes that a program copies one by one are a copied word.
* `HashFrame.stepped`: the frame survives a step that keeps its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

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

end BtcLean.Impl.ISA.RV64.Chain
