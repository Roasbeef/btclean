import BtcLean.Impl.ISA.X86.EngineWitnessCloneOutputMove

/-!
  # Both prefixes after publication

  Checked claims:
  * The output pointer and record prefixes grow together, preserving
    all earlier input slots and rows.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {w : State} {space : TxCopy.Buffers permissions body}

/-- Publishing the destination address appends a complete output
with every byte from the original transaction at the current index. -/
theorem OutputMove.publish (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (loop : CloneOutput body i a b n z) (lt : n < body.outputs.val.length)
    (copy : OutputMove entry.space n z w)
    (mem : heap = storeLE 8 w.mem (TxCopy.outputTable + word (8 * n))
      (TxCopy.outputRows + word (32 * n))) :
    TxCopy.Prefix a.mem TxFixture.outputPtr TxCopy.outputTable TxCopy.outputRows 32 (n + 1)
      heap := by
  have small := lt.trans_le entry.tx.limits.outputs
  rw [mem]
  refine loop.done.next (by omega) (by omega) ?_ copy.frame ?_
    (fun _ _ gap => gap.read_store ..) (readLE_store64 ..)
  · apply RV64.EngineWitness.separate
    · change 0x4200000 + _ ≤ _
      omega
    · change 0x4600000 + _ ≤ _
      omega
    left
    change 0x4200000 + _ ≤ 0x4600000
    omega
  intro k hk
  rw [copy.mem, TxCopy.outputWrites_byte hk]
  exact loop.source entry start lt hk

/-- The output row array starts after the input rows, and the output
pointer table lies between the input pointers and input records. -/
theorem OutputMove.inputs (entry : CloneAt body i method ptr code t a)
    (loop : CloneOutput body i a b n z) (lt : n < body.outputs.val.length)
    (copy : OutputMove entry.space n z w)
    (store : Framed w.mem heap (TxCopy.outputTable + word (8 * n)) 8) :
    TxCopy.Prefix a.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96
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

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
