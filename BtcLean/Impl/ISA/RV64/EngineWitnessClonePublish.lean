import BtcLean.Impl.ISA.RV64.EngineWitnessCloneSource
import BtcLean.Impl.ISA.RV64.EngineWitnessCloneRetained

/-!
  # Publishing one copied input

  Checked claims:
  * A completed 96-byte copy followed by its table write extends the
    active prefix by exactly the record at the source cursor.
  * If the input loop has reached its bound, the fourth request and
    reply preserve the completed prefix for the two signing passes.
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

variable {z : State} {n : Nat}

/-- A copy from the actual table entry followed by publication of its
new address retains every previous row and adds the original next record. -/
theorem CloneInput.publish (entry : CloneAt body i method ptr code t c)
    {offset : Nat} (loop : CloneInput body i c.mem n z offset)
    (active : n < body.inputs.val.length)
    (copy : Framed z.mem m (TxCopy.inputRows + word (96 * n)) 96)
    (bytes : ∀ k, k < 96 → m (TxCopy.inputRows + word (96 * n) + word k) =
      z.mem (readLE z.mem (z.regs 6 + word (8 * offset)) 8 + word k))
    (publish : Framed m heap (TxCopy.inputTable + word (8 * n)) 8)
    (slot : readLE heap (TxCopy.inputTable + word (8 * n)) 8 =
      TxCopy.inputRows + word (96 * n)) :
    TxCopy.Prefix c.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96 (n + 1)
      heap := by
  have small := active.trans_le entry.tx.limits.inputs
  refine loop.done.next (by omega) (by omega) ?_ copy ?_ publish slot
  · apply separate
    · change 0x4100000 + _ ≤ _
      omega
    · change 0x4300000 + _ ≤ _
      omega
    left
    change 0x4100000 + _ ≤ 0x4300000
    omega
  intro k hk
  rw [bytes _ hk, loop.slot entry active]
  exact loop.source entry active hk

/-- An exhausted prefix supplies the input fields in order after the
fourth allocation. The hypothesis explicitly requires the completed
input loop, separately from the initialization at index zero. -/
theorem CloneInput.finish (entry : CloneAt body i method ptr code t c)
    (sizes : CloneTypes c.mem)
    {offset : Nat} (loop : CloneInput body i c.mem body.inputs.val.length z offset)
    (scratch : Memory) :
    ∃ a b, CloneOutputs body entry.space scratch z a b ∧
      CloneFrame c.mem b.mem ∧ CloneLocal body b.mem ∧
      TxCopy.Prefix c.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96
        body.inputs.val.length b.mem ∧
      TxCopy.InputPass b.mem body i ptr code.length 0 0 := by
  obtain ⟨a, b, outputs⟩ := loop.outputs entry sizes scratch
  exact ⟨a, b, outputs, loop.kept.trans outputs.kept, outputs.fields loop.fields,
    outputs.prefix loop, outputs.beginSigning entry loop⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
