import BtcLean.Impl.ISA.X86.EngineWitnessCloneSpan

/-!
  # Reading the indexed input from the original transaction

  Checked claims:
  * The scaled load resolves the original input at each index.
  * Every source byte is unchanged, including the selected input.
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

/-- The active slot in the original pointer array names the input
record for that index, including the distinguished selected slot. -/
theorem CloneInput.slot (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (loop : CloneInput body i a b n z)
    (lt : n < body.inputs.val.length) :
    readLE z.mem (z.regs 6 + 8 * z.regs 1) 8 = TxFixture.inputPtr i n := by
  have small := lt.trans_le entry.tx.limits.inputs
  rw [loop.origin.2, loop.cursor, show (8 : Word) * word n = word (8 * n) by
    rw [word, word, BitVec.ofNat_mul]; rfl]
  refine ((transactionKept (start.kept loop.kept)).read ?_).trans (entry.tx.input n lt).1
  intro j hj
  rw [tableNat small]
  exact .inr (.inr ⟨by omega, by omega⟩)

/-- The indexed source still has all 96 bytes from the entry transaction. -/
theorem CloneInput.source (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (loop : CloneInput body i a b n z)
    (lt : n < body.inputs.val.length) {k : Nat} (hk : k < 96) :
    z.mem (TxFixture.inputPtr i n + word k) = a.mem (TxFixture.inputPtr i n + word k) := by
  have small := lt.trans_le entry.tx.limits.inputs
  apply transactionKept (start.kept loop.kept)
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, recordNat i small,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by split <;> omega)]
  unfold TxFixture.Region
  split <;> omega

/-- Both source accesses are among the original readable objects. -/
theorem inputReadable (i : Nat) (small : n < 2 ^ 15) :
    UserSpan permissions.readable (0x1000000 + word (8 * n)) 8 ∧
    UserSpan permissions.readable (TxFixture.inputPtr i n) 96 :=
  ⟨readable (by rw [tableNat small]; omega),
    readable (by rw [recordNat i small]; split <;> omega)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
