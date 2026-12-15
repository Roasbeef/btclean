import BtcLean.Impl.ISA.RV64.EngineWitnessCloneOutputs

/-!
  # The source of the next input record

  Checked claims:
  * Each in-range index resolves to the original record, including
    the separate record at the selected index.
  * All 96 source bytes still have their original values.
  * Each pointer and record position is writable in the granted ranges.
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

private theorem tableNat (small : n < 2 ^ 15) :
    ((0x1000000 : Word) + word (8 * n)).toNat = 0x1000000 + 8 * n := by
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64)]
  change (0x1000000 + _) % _ = _
  omega

private theorem recordNat (i : Nat) (small : n < 2 ^ 15) :
    (TxFixture.inputPtr i n).toNat = if i = n then 0x4000 else 0x2800000 + 96 * n := by
  unfold TxFixture.inputPtr
  split
  · rfl
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 96 * n < 2 ^ 64)]
  change (0x2800000 + _) % _ = _
  omega

/-- Reading an active slot from the loop's own source pointer names
the original record for exactly that index. -/
theorem CloneInput.slot (entry : CloneAt body i method ptr code t c)
    {offset : Nat} (loop : CloneInput body i c.mem n z offset)
    (active : n < body.inputs.val.length) :
    readLE z.mem (z.regs 6 + word (8 * offset)) 8 = TxFixture.inputPtr i n := by
  have small := active.trans_le entry.tx.limits.inputs
  rw [loop.origin.2]
  refine ((transactionKept loop.kept.kept).read ?_).trans (entry.tx.input n active).1
  intro j hj
  rw [tableNat small]
  exact .inr (.inr ⟨by omega, by omega⟩)

/-- The 96 bytes at the reloaded pointer come from this original input,
with the selected input's distinct address treated separately. -/
theorem CloneInput.source (entry : CloneAt body i method ptr code t c)
    {offset : Nat} (loop : CloneInput body i c.mem n z offset)
    (active : n < body.inputs.val.length)
    {k : Nat} (lt : k < 96) :
    z.mem (TxFixture.inputPtr i n + word k) = c.mem (TxFixture.inputPtr i n + word k) := by
  have small := active.trans_le entry.tx.limits.inputs
  apply transactionKept loop.kept.kept
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, recordNat i small,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by split <;> omega)]
  unfold TxFixture.Region
  split <;> omega

/-- The original table and every source record are readable, and the
new table and row have precisely the requested storage at this index. -/
theorem CloneInput.access (space : TxCopy.Buffers permissions body)
    (active : n < body.inputs.val.length) (i : Nat) :
    DataAccess space.inputs.grant.readable (0x1000000 + word (8 * n)) 8 ∧
    (TxFixture.inputPtr i n).toNat % 8 = 0 ∧
    Span space.inputs.grant.readable (TxFixture.inputPtr i n) 96 ∧
    DataAccess space.inputs.grant.writable (TxCopy.inputTable + word (8 * n)) 8 ∧
    Span space.inputs.grant.writable (TxCopy.inputRows + word (96 * n)) 96 := by
  have small := active.trans_le space.bounds.inputs
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, space.inputs.write.field _ _ (by omega)⟩
  · rw [tableNat small]
    omega
  · exact (readable (by rw [tableNat small]; omega)).mono (CloneInput.prior space).2.1
  · rw [recordNat i small]
    split <;> omega
  · exact (readable (by rw [recordNat i small]; split <;> omega)).mono
      (CloneInput.prior space).2.1
  · rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    change ((0x4100000 + _) % _) % 8 = _
    omega
  exact (space.inputPointers.write.field _ _ (by omega)).mono
    (fun a h => space.inputs.prior.2.2 a (space.outputPointers.prior.2.2 a h))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
