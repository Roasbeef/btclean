import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeTxid

/-!
  # Both RV64 output-number calls

  The two continuations load the output number from the address
  retained in x23, then submit the four local bytes to SHA.

  Checked claims:
  * The actual call goes to the measured writer with length four.
  * Both continuations preserve the loop indices and selected input.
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

/-- The isolated call continues directly to script serialization.
The full vector first checks the signed position. -/
def pointReturn (method : UInt8) : Word :=
  coreRV64SignatureHashBase + (if anyoneCanPay method.toUInt32 then 358 else 588)

/-- The isolated output number call saves the original offset after
copying the four bytes. -/
def indexMem (m : Memory) (i j : Nat) (method : UInt8) : Memory :=
  let copy := wordCopy m (row (inputSource i j method.toUInt32) + 32) (hashFrame + 152)
  if anyoneCanPay method.toUInt32 then store64 copy hashFrame (word (104 * i)) else copy

/-- Both sites load the same source used by the preceding txid call.
Only the short path also stores x25 for the sequence lookup. -/
theorem vout
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (slots : Slots body method m)
    (source : r 23 = row (inputSource i j method.toUInt32))
    (indirect : anyoneCanPay method.toUInt32 → r 25 = word (104 * i))
    (bound : inputSource i j method.toUInt32 < 2 ^ 15) :
    CheckedArrives permissions ⟨idReturn method, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = pointReturn method ∧
      t.regs 10 = context ∧ t.regs 11 = hashFrame + 152 ∧ t.regs 12 = 4 ∧
      InputRegs q i j t.regs ∧ t.mem = indexMem m i j method) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  unfold idReturn pointReturn indexMem
  by_cases one : anyoneCanPay method.toUInt32
  · simp only [ite_eq_left one]
    rv_window mapped ex
    rw [top, source]
    refine ⟨(row_access bound).2.1, access (by decide), ?_⟩
    rw [slots.2.2.2.1]
    have off := indirect one
    rv_stores mapped ex as written with [top, off]
    exact ⟨_, .refl, rfl, rfl, ctx, rfl, rfl,
      ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩
  simp only [ite_eq_right one]
  rv_window mapped ex
  rw [top, source]
  refine ⟨(row_access bound).2.1, access (by decide), ?_⟩
  rw [slots.2.2.2.1]
  rv_stores mapped ex as written with []
  exact ⟨_, .refl, rfl, rfl, ctx, rfl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
