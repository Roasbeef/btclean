import BtcLean.Impl.ISA.RV64.ModelScene
import BtcLean.Impl.ISA.Spend.TxGaps

/-!
  # The images in an example memory on RV64

  Every fact on the linked code, the constants and the cells of the runtime needs only the bytes
  of the images and the stack bound of the goroutine. So it also holds for a memory that differs
  elsewhere, for example in the script of the signed input.

  Checked claims:
  * A memory that agrees with such a memory below the slots of the transaction and in the word
    below the stack holds the same images.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory holds the linked code, the constants and the cells of the runtime. -/
structure Based (m : Memory) : Prop where
  /-- The bytes of each segment. -/
  loaded (seg : Segment) (mem : seg ∈ segments) (j : Nat) (lt : j < seg.size) :
    m (seg.start + word j) = seg.byte j
  /-- The stack bound of the goroutine. -/
  guard : readLE m (thread + 16) 8 = Scene.limit

/-- Changes outside the area of the images and the word below the stack keep them. -/
theorem Based.keep {m n : Memory} (h : Based m)
    (same : ∀ x : BitVec 64, 0xf000 ≤ x.toNat ∧ x.toNat < 0x1000000 ∨
      0x7ffffffffffff8 ≤ x.toNat ∧ x.toNat < 0x80000000000000 → n x = m x) : Based n := by
  refine ⟨fun seg mem j lt => (same _ (.inl ?_)).trans (h.loaded seg mem j lt), ?_⟩
  · have bound := (Spend.TxFixture.before fits).2.2 seg mem
    have low : 0xf000 ≤ seg.start.toNat := bound.1
    have top : seg.start.toNat + seg.size ≤ 0x1000000 := bound.2
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · refine Eq.trans ?_ h.guard
    have at_ : (thread + 16).toNat = 0x7ffffffffffff8 := by decide
    have byte (j : Nat) (lt : j < 8) : n (thread + 16 + BitVec.ofNat 64 j) =
        m (thread + 16 + BitVec.ofNat 64 j) := same _ (.inr (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, at_]
      omega))
    simp only [readLE, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide),
      byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide),
      byte 7 (by decide)]

end BtcLean.Impl.ISA.RV64.Model
