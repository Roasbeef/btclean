import BtcLean.Impl.ISA.RV64.EngineWitnessCloneOutputMove

/-!
  # The effect of publishing an output pointer

  Checked claims:
  * All completed outputs retain the same index and original bytes.
  * Both the output stores and publication preserve every input.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {n : Nat} {z w : State} {space : TxCopy.Buffers permissions body}

/-- The new record and pointer together extend the matching output prefix. -/
theorem OutputMove.publish (entry : CloneAt body i method ptr code t c)
    (loop : CloneOutput body i c.mem n z) (lt : n < body.outputs.val.length)
    (copy : OutputMove entry.space n z w)
    (mem : heap = storeLE 8 w.mem (TxCopy.outputTable + word (8 * n))
      (TxCopy.outputRows + word (32 * n))) :
    TxCopy.Prefix c.mem TxFixture.outputPtr TxCopy.outputTable TxCopy.outputRows 32 (n + 1)
      heap := by
  have small := lt.trans_le entry.tx.limits.outputs
  rw [mem]
  refine loop.done.next (by omega) (by omega) ?_ copy.frame ?_
    (fun _ _ gap => gap.read_store ..) (Scan.read_eight ..)
  · apply separate
    · change 0x4200000 + _ ≤ _
      omega
    · change 0x4600000 + _ ≤ _
      omega
    left
    change 0x4200000 + _ ≤ 0x4600000
    omega
  intro k hk
  rw [copy.mem, TxCopy.outputWrites_byte hk]
  exact loop.source entry lt hk

/-- The output row array starts after the input rows, and the output
pointer table lies between the input pointers and input records. -/
theorem OutputMove.inputs (entry : CloneAt body i method ptr code t c)
    (loop : CloneOutput body i c.mem n z) (lt : n < body.outputs.val.length)
    (copy : OutputMove entry.space n z w)
    (store : Framed w.mem heap (TxCopy.outputTable + word (8 * n)) 8) :
    TxCopy.Prefix c.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96
      body.inputs.val.length heap := by
  have iMax := entry.tx.limits.inputs
  have oMax := lt.trans_le entry.tx.limits.outputs
  have slots : TxCopy.inputTable.toNat + 8 * body.inputs.val.length ≤
      TxCopy.outputTable.toNat := by change 0x4100000 + _ ≤ 0x4200000; omega
  have rows : TxCopy.inputRows.toNat + 96 * body.inputs.val.length ≤
      TxCopy.outputRows.toNat := by change 0x4300000 + _ ≤ 0x4600000; omega
  have below : TxCopy.outputTable.toNat + 8 * 2 ^ 17 ≤ TxCopy.inputRows.toNat := by decide
  refine (loop.inputs.after copy.frame ?_ ?_).after store ?_ ?_
  · exact (separate (by decide : TxCopy.outputRows.toNat + 32 * 2 ^ 17 ≤ 2 ^ 64)
      (slots.trans (by decide)) (.inr (slots.trans (by decide)))).storeField _ _ (by omega)
  · exact (separate (by decide : TxCopy.outputRows.toNat + 32 * 2 ^ 17 ≤ 2 ^ 64)
      (rows.trans (by decide)) (.inr rows)).storeField _ _ (by omega)
  · exact (separate (below.trans (by decide)) (slots.trans (by decide))
      (.inr slots)).storeField _ _ (by omega)
  exact (separate (below.trans (by decide)) (rows.trans (by decide))
    (.inl below)).storeField _ _ (by omega)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
