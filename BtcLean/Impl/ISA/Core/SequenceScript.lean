import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.Spend.TxOverlay

/-!
  # Core's external locking script storage

  Both targets read the biased length as a four-byte field. The
  caller installs it in the low half of a word and stores the
  script bytes separately.

  Checked claims:
  * Reading the low half recovers every length below 2^32.
  * The external image represents the original locking bytes.
  * Both conclusions hold with arbitrary caller bytes outside the segments.
-/

namespace BtcLean.Impl.ISA.Core.SequenceScript

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

variable {parts : List Segment} {lower i n : Nat} {base : Word}

private theorem lowerHalf (m : Memory) (a : Word) :
    readLE m a 4 = Count.zx (readLE m a 8) := by
  simp only [readLE, Count.zx, BitVec.truncate, BitVec.zeroExtend]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

/-- A four-byte read of the size field recovers the stored length
when the biased length fits in 32 bits. -/
theorem readSize (ok : Segment.ordered lower parts = true)
    (idx : parts[i]? = some (.field base (word n))) (fit : n < 2 ^ 32) :
    readLE (Segment.load parts) base 4 = word n := by
  rw [lowerHalf, Segment.readField ok idx, Count.zeroWord fit]

/-- The installed script occupies the half-open range from its data
pointer to that pointer plus its length, with no wrap. -/
theorem script {bytes : List UInt8} (ok : Segment.ordered lower parts = true)
    (idx : parts[i]? = some (.image base (bytes.map UInt8.toBitVec).toArray))
    (small : bytes.length ≤ 10000) (room : base.toNat + 10000 < 2 ^ 64) :
    ScriptRange (Segment.load parts) base (base + word bytes.length) bytes := by
  refine ⟨?_, by omega, ?_⟩
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  · intro j hj
    have seen := Segment.mapped ok idx j (by simpa using hj)
    simpa [word, getElem!_pos, hj] using seen

variable {fallback : Memory}

/-- Reading the low half of a listed field recovers the original
size independently of the caller's bytes outside the table. -/
theorem readSizeWith (ok : Segment.ordered lower parts = true)
    (idx : parts[i]? = some (.field base (word n))) (fit : n < 2 ^ 32) :
    readLE (Segment.loadWith fallback parts) base 4 = word n := by
  refine Eq.trans ?_ (readSize ok idx fit)
  rw [lowerHalf, lowerHalf (Segment.load parts), Segment.readFieldWith ok idx,
    Segment.readField ok idx]

/-- The entire listed script still occupies its advertised range
when the caller supplies the other bytes. -/
theorem scriptWith {bytes : List UInt8} (ok : Segment.ordered lower parts = true)
    (idx : parts[i]? = some (.image base (bytes.map UInt8.toBitVec).toArray))
    (small : bytes.length ≤ 10000) (room : base.toNat + 10000 < 2 ^ 64) :
    ScriptRange (Segment.loadWith fallback parts) base (base + word bytes.length) bytes := by
  apply (script ok idx small room).after
  intro j hj
  exact Segment.overlay (Segment.listed idx) j (by simpa [Segment.image] using hj)

end BtcLean.Impl.ISA.Core.SequenceScript
