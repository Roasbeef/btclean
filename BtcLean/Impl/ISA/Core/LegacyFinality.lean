import BtcLean.Impl.ISA.Core.LegacyBody
import BtcLean.Impl.ISA.CoreHeap

/-!
  # The signature checker and finality use the same transaction

  The Core finality proofs already read the two input pointers,
  the sequence at offset 72 of each 104-byte record, and the
  lock time. The legacy checker layout supplies exactly these reads.

  Checked claims:
  * The entire sequence vector satisfies the existing Core input relation.
  * A disjoint finality frame gives the existing Core heap relation.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

variable {m : Memory} {body : TxBody} {sp : Word} {n : Nat}

/-- The two vector pointers and all sequence loads agree with the
input representation used by both Core finality proofs. -/
theorem BodyAt.sequences (h : BodyAt m body) (limits : Spend.TxLimits body) :
    Core.Inputs m (readLE m transaction 8) (readLE m (transaction + 8) 8)
      (body.inputs.val.map (·.sequence.toBitVec)) := by
  constructor
  · rw [List.length_map, Nat.mul_comm]
    exact (h.toHeaderAt.sizes limits).1
  intro i hi
  rw [List.length_map] at hi
  rw [List.getElem_map, h.inputStart, Nat.mul_comm i, BitVec.ofNat_add,
    ← BitVec.add_assoc]
  exact (h.input i hi).1.2.2.1

/-- With the finality frame disjoint from the header and input
storage, the same bytes also represent the Core finality heap. -/
theorem BodyAt.finality (h : BodyAt m body) (limits : Spend.TxLimits body)
    (head : DisjointRead sp n transaction 56)
    (rows : DisjointRead sp n 0x2500000 (body.inputs.val.length * 104)) :
    Core.Heap m sp n transaction body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)) := by
  refine ⟨head, ?_, h.lockTime, h.sequences limits⟩
  rw [h.inputStart, List.length_map]
  exact rows

end BtcLean.Impl.ISA.Core.Legacy
