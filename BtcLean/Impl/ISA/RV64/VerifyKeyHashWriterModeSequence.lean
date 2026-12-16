import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModePayload
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSequencePath

/-!
  # The RV64 sequence load and effective input count

  The selected row offset can be nonzero even when the serialized
  index is zero. The higher count slot always bounds the latter.

  Checked claims:
  * The selected offset determines the four sequence bytes.
  * The loop advances the two effective cursors and compares the new
    position with the effective count before attempting another input.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)

/-- The saved row offset controls both the source and the sequence
copied into the four-byte argument. -/
theorem sequenceCall {k : Nat}
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (slots : Slots body method m)
    (header : HeaderAt m body) (slot : readLE m hashFrame 8 = word (104 * k))
    (bound : k < 2 ^ 15) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 656, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = coreRV64SignatureHashBase + 678 ∧
      t.regs 10 = context ∧ t.regs 11 = hashFrame + 144 ∧ t.regs 12 = 4 ∧
      InputRegs q i j t.regs ∧ t.mem = wordCopy m (row k + 72) (hashFrame + 144)) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  rv_window mapped ex
  rw [top, tx]
  refine ⟨transactionRead (by decide), access (by decide), access (by decide), ?_⟩
  rw [header.inputStart, slot, slots.2.2.2.2.2,
    ← BitVec.add_assoc 0x2500000 (word (104 * k)) 72]
  refine ⟨(row_access bound).2.2, ?_⟩
  rv_stores mapped ex as written with []
  rw [← BitVec.add_assoc 0x2500000 (word (104 * k)) 72]
  exact ⟨_, .refl, rfl, rfl, ctx, rfl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

/-- The effective count fits the loop range on both branches. -/
theorem countBound (limits : Spend.TxLimits body) :
    inputCount body method.toUInt32 ≤ 2 ^ 15 := by
  unfold inputCount
  split
  · decide
  exact limits.inputs

/-- The loop compares the incremented position with the count
saved by the actual count writer. -/
theorem sequenceBack
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (slots : Slots body method m)
    (limits : Spend.TxLimits body) (active : j < (inputCount body method.toUInt32)) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 678, r, m⟩ (fun t =>
      t.pc = (if j + 1 < inputCount body method.toUInt32 then coreRV64SignatureHashBase + 312
        else coreRV64SignatureHashBase + 690) ∧
      InputRegs q i (j + 1) t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  have n := countBound (method := method) limits
  have inc : ((word j + 1).truncate 32).signExtend 64 = word (j + 1) := by
    rw [show word j + 1 = word (j + 1) from (BitVec.ofNat_add j 1).symm]
    exact Tokenizer.extend_small (by omega)
  have next : word (104 * j) + 104 = word (104 * (j + 1)) := by
    rw [Nat.mul_add, Nat.mul_one, word, word, BitVec.ofNat_add]
    rfl
  have a : (word (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  have b : (word (inputCount body method.toUInt32)).toNat = (inputCount body method.toUInt32) :=
    Nat.mod_eq_of_lt (by omega)
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [slots.2.2.1, index, offset, inc, next]
  refine ⟨_, .refl, ?_, ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, rfl, rfl,
    selected⟩, rfl⟩
  by_cases more : j + 1 < inputCount body method.toUInt32
  · rw [ite_eq_left (by simpa [BitVec.lt_def, a, b] using more), ite_eq_left more]
    rfl
  rw [ite_eq_right (by simpa [BitVec.lt_def, a, b] using more), ite_eq_right more]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
