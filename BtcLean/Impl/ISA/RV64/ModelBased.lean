import BtcLean.Impl.ISA.RV64.ModelImages
import BtcLean.Impl.ISA.Spend.TxGaps

/-!
  # The images in an example memory on RV64

  Every fact on the linked code, the constants and the cells of the runtime needs only the bytes
  of the images. So it also holds for a memory that differs elsewhere, for example in the script
  of the signed input.

  Checked claims:
  * A memory that agrees with such a memory below the slots of the transaction holds the same
    images.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory holds the linked code, the constants and the cells of the runtime. -/
structure Based (m : Memory) : Prop where
  /-- The bytes of each segment. -/
  loaded (seg : Segment) (mem : seg ∈ segments) (j : Nat) (lt : j < seg.size) :
    m (seg.start + word j) = seg.byte j

/-- Changes outside the area of the images keep them. -/
theorem Based.keep {m n : Memory} (h : Based m)
    (same : ∀ x : BitVec 64, 0xf000 ≤ x.toNat → x.toNat < 0x1000000 → n x = m x) : Based n := by
  refine ⟨fun seg mem j lt => (same _ ?_ ?_).trans (h.loaded seg mem j lt)⟩ <;>
  · have bound := (Spend.TxFixture.before fits).2.2 seg mem
    have low : 0xf000 ≤ seg.start.toNat := bound.1
    have top : seg.start.toNat + seg.size ≤ 0x1000000 := bound.2
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

end BtcLean.Impl.ISA.RV64.Model
