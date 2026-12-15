import BtcLean.Impl.ISA.X86.EngineWitnessCloneOutput

/-!
  # Reading the selected source output

  Checked claims:
  * The scaled pointer read and every record byte belong to the
    source transaction at the current output index.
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

/-- The active slot in the original pointer array names the output
record for that index, in the unmodified source transaction. -/
theorem CloneOutput.slot (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (loop : CloneOutput body i a b n z)
    (lt : n < body.outputs.val.length) :
    readLE z.mem (z.regs 6 + 8 * z.regs 1) 8 = TxFixture.outputPtr n := by
  have small := lt.trans_le entry.tx.limits.outputs
  rw [loop.origin, loop.cursor, show (8 : Word) * word n = word (8 * n) by
    rw [word, word, BitVec.ofNat_mul]; rfl]
  refine ((transactionKept (start.kept loop.kept)).read ?_).trans (entry.tx.output n lt).1
  intro j hj
  rw [tableNat small]
  exact .inr (.inr ⟨by omega, by omega⟩)

/-- The indexed source still has all 32 bytes from the entry transaction. -/
theorem CloneOutput.source (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (loop : CloneOutput body i a b n z)
    (lt : n < body.outputs.val.length) {k : Nat} (hk : k < 32) :
    z.mem (TxFixture.outputPtr n + word k) = a.mem (TxFixture.outputPtr n + word k) := by
  have small := lt.trans_le entry.tx.limits.outputs
  apply transactionKept (start.kept loop.kept)
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, recordNat small,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  unfold TxFixture.Region
  omega

/-- The original source slot and output record lie within the readable range. -/
theorem outputReadable (small : n < 2 ^ 17) :
    UserSpan permissions.readable (0x2000000 + word (8 * n)) 8 ∧
    UserSpan permissions.readable (TxFixture.outputPtr n) 32 :=
  ⟨readable (by rw [tableNat small]; omega), readable (by rw [recordNat small]; omega)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
