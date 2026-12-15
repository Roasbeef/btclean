import BtcLean.Impl.ISA.RV64.EngineWitnessCloneOutput

/-!
  # Reading the original output table and writing the two fresh arrays

  Checked claims:
  * The current pointer names the original 32-byte output record.
  * The typed grants cover precisely the required pointer and row.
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

/-- All previous permissions remain available during output copying. -/
theorem CloneOutput.prior (space : TxCopy.Buffers permissions body) :
    permissions.Within space.outputs.grant := by
  have before := CloneInput.prior space
  exact ⟨fun x h => space.outputs.prior.1 x (before.1 x h),
    fun x h => space.outputs.prior.2.1 x (before.2.1 x h),
    fun x h => space.outputs.prior.2.2 x (before.2.2 x h)⟩

private theorem tableNat (small : n < 2 ^ 17) :
    ((0x2000000 : Word) + word (8 * n)).toNat = 0x2000000 + 8 * n := by
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64)]
  change (0x2000000 + _) % _ = _
  omega

private theorem recordNat (small : n < 2 ^ 17) :
    (TxFixture.outputPtr n).toNat = 0x2c00000 + 32 * n := by
  rw [TxFixture.outputPtr, word, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 32 * n < 2 ^ 64)]
  change (0x2c00000 + _) % _ = _
  omega

/-- The moving table pointer addresses the corresponding original output. -/
theorem CloneOutput.slot (entry : CloneAt body i method ptr code t c)
    (loop : CloneOutput body i c.mem n z) (lt : n < body.outputs.val.length) :
    readLE z.mem (z.regs 6) 8 = TxFixture.outputPtr n := by
  have small := lt.trans_le entry.tx.limits.outputs
  rw [loop.origin]
  refine ((transactionKept loop.kept.kept).read ?_).trans (entry.tx.output n lt).1
  intro j hj
  rw [tableNat small]
  exact .inr (.inr ⟨by omega, by omega⟩)

/-- No earlier response or row write has changed this source record. -/
theorem CloneOutput.source (entry : CloneAt body i method ptr code t c)
    (loop : CloneOutput body i c.mem n z) (lt : n < body.outputs.val.length)
    {k : Nat} (hk : k < 32) :
    z.mem (TxFixture.outputPtr n + word k) = c.mem (TxFixture.outputPtr n + word k) := by
  have small := lt.trans_le entry.tx.limits.outputs
  apply transactionKept loop.kept.kept
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, recordNat small,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact .inr (.inr ⟨by omega, by omega⟩)

/-- Each output row and table slot lies beyond the original memory. -/
theorem CloneOutput.fresh (small : n < 2 ^ 17) :
    CloneSpan (TxCopy.outputRows + word (32 * n)) 32 ∧
    CloneSpan (TxCopy.outputTable + word (8 * n)) 8 :=
  ⟨(show CloneSpan TxCopy.outputRows (32 * 2 ^ 17) by unfold CloneSpan; decide).field
      (by omega) (by decide) (by omega),
    (show CloneSpan TxCopy.outputTable (8 * 2 ^ 17) by unfold CloneSpan; decide).field
      (by omega) (by decide) (by omega)⟩

/-- The two source ranges are readable and only the granted destinations
are needed to publish this active output. -/
theorem CloneOutput.access (space : TxCopy.Buffers permissions body)
    (lt : n < body.outputs.val.length) :
    DataAccess space.outputs.grant.readable (0x2000000 + word (8 * n)) 8 ∧
    (TxFixture.outputPtr n).toNat % 8 = 0 ∧
    Span space.outputs.grant.readable (TxFixture.outputPtr n) 32 ∧
    DataAccess space.outputs.grant.writable (TxCopy.outputTable + word (8 * n)) 8 ∧
    Span space.outputs.grant.writable (TxCopy.outputRows + word (32 * n)) 32 := by
  have small := lt.trans_le space.bounds.outputs
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨(fresh small).2.2.2, ?_⟩, space.outputs.write.field _ _ (by omega)⟩
  · rw [tableNat small]
    omega
  · exact (readable (by rw [tableNat small]; omega)).mono (prior space).2.1
  · rw [recordNat small]
    omega
  · exact (readable (by rw [recordNat small]; omega)).mono (prior space).2.1
  exact (space.outputPointers.write.field _ _ (by omega)).mono
    (fun a h => space.outputs.prior.2.2 a (space.inputs.prior.2.2 a h))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
