import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSkipPath

/-!
  # The RV64 sequence argument and loop edge

  Both script paths reach the same load of the original sequence.
  The return increments a 32-bit row number and a 64-bit offset.

  Checked claims:
  * The wire copy uses offset 72 of the same active record.
  * The next index and offset advance together without wrap.
  * The checked branch reenters the loop exactly for an active row.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}


/-- The common sequence path reloads the original vector, indexes it
with the saved byte offset and passes the four-byte sequence copy. -/
theorem sequenceCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (slots : InputFields body m)
    (header : HeaderAt m body) (slot : readLE m hashFrame 8 = word (104 * j))
    (bound : j < 2 ^ 15) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 656, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64SignatureHashBase + 678 ∧
      t.regs 10 = context ∧ t.regs 11 = hashFrame + 144 ∧ t.regs 12 = 4 ∧
      InputRegs q i j t.regs ∧ t.mem = wordCopy m (row j + 72) (hashFrame + 144)) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  rv_window mapped ex
  rw [top, tx]
  refine ⟨transactionRead (by decide), access (by decide), access (by decide), ?_⟩
  rw [header.inputStart, slot, slots.2.2.2.2.2,
    ← BitVec.add_assoc 0x2500000 (word (104 * j)) 72]
  refine ⟨(row_access bound).2.2, ?_⟩
  rv_stores mapped ex as written with []
  rw [← BitVec.add_assoc 0x2500000 (word (104 * j)) 72]
  exact ⟨_, .refl, rfl, rfl, ctx, rfl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

/-- The sequence copy remains below the receiver. -/
theorem sequence_frame (m : Memory) (j : Nat) :
    Framed m (wordCopy m (row j + 72) (hashFrame + 144)) (hashFrame + 72) 536 :=
  fun _ _ gap => (gap.storeField 72 4 (by decide)).read_store _ _

/-- The full-vector input loop either repeats at +312 or reaches
the output decision at +690 with both counters advanced. -/
theorem sequenceBack
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (slots : InputFields body m)
    (limits : Spend.TxLimits body) (active : j < body.inputs.val.length) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 678, r, m⟩ (fun t =>
      t.pc = (if j + 1 < body.inputs.val.length then coreRV64SignatureHashBase + 312
        else coreRV64SignatureHashBase + 690) ∧
      InputRegs q i (j + 1) t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  have n := limits.inputs
  have inc : ((word j + 1).truncate 32).signExtend 64 = word (j + 1) := by
    rw [show word j + 1 = word (j + 1) from (BitVec.ofNat_add j 1).symm]
    exact Tokenizer.extend_small (by omega)
  have next : word (104 * j) + 104 = word (104 * (j + 1)) := by
    rw [Nat.mul_add, Nat.mul_one, word, word, BitVec.ofNat_add]
    rfl
  have a : (word (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  have b : (word body.inputs.val.length).toNat = body.inputs.val.length :=
    Nat.mod_eq_of_lt (by omega)
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [slots.2.2.1, index, offset, inc, next]
  refine ⟨_, .refl, ?_, ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, rfl, rfl,
    selected⟩, rfl⟩
  by_cases more : j + 1 < body.inputs.val.length
  · rw [ite_eq_left (by simpa [BitVec.lt_def, a, b] using more), ite_eq_left more]
    rfl
  rw [ite_eq_right (by simpa [BitVec.lt_def, a, b] using more), ite_eq_right more]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
