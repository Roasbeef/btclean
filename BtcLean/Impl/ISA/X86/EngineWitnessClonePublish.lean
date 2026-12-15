import BtcLean.Impl.ISA.X86.EngineWitnessCloneTransfer

/-!
  # The published input prefix

  Checked claims:
  * The new row matches the original bytes for this index.
  * Writing the row's address extends the two prefixes together.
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

/-- The vector stores leave every other byte unchanged. -/
theorem CloneTransfer.frame (copy : CloneTransfer space i n z w) :
    Framed z.mem w.mem (TxCopy.inputRows + word (96 * n)) 96 := by
  rw [copy.mem]
  exact copyFields_span _ _ _ 12 12 le_rfl (by decide)

/-- Reading back any byte in the copied row yields its value in the
original transaction, even if the source is the selected input. -/
theorem CloneTransfer.bytes (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (loop : CloneInput body i a b n z)
    (lt : n < body.inputs.val.length) (copy : CloneTransfer entry.space i n z w)
    (k : Nat) (hk : k < 96) :
    w.mem (TxCopy.inputRows + word (96 * n) + word k) =
      a.mem (TxFixture.inputPtr i n + word k) := by
  rw [copy.mem, cloneByte (by decide) hk]
  exact loop.source entry start lt hk

/-- The new table slot identifies the copied row. All earlier slots
still identify the original records at their respective indices. -/
theorem CloneTransfer.publish (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (loop : CloneInput body i a b n z)
    (lt : n < body.inputs.val.length) (copy : CloneTransfer entry.space i n z w)
    (mem : heap = storeLE 8 w.mem (TxCopy.inputTable + word (8 * n))
      (TxCopy.inputRows + word (96 * n))) :
    TxCopy.Prefix a.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96 (n + 1)
      heap := by
  have small := lt.trans_le entry.tx.limits.inputs
  rw [mem]
  refine loop.done.next (by omega) (by omega) ?_ copy.frame (copy.bytes entry start loop lt)
    (fun _ _ gap => gap.read_store ..) (readLE_store64 ..)
  apply RV64.EngineWitness.separate
  · change 0x4100000 + _ ≤ _
    omega
  · change 0x4300000 + _ ≤ _
    omega
  left
  change 0x4100000 + _ ≤ 0x4300000
  omega

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
