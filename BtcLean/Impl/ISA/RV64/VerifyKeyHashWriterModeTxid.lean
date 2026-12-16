import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeCursor
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputPoint

/-!
  # The two RV64 txid loads

  The full vector uses x24 at +556. ANYONECANPAY uses the byte
  offset saved before the loop at +322.

  Checked claims:
  * Both branches pass the measured address and 32 bytes to Write.
  * The active row and the selected offset survive at the call.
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

/-- The isolated row and the ordinary loop resume at different
loads of the output number. -/
def idReturn (method : UInt8) : Word :=
  coreRV64SignatureHashBase + (if anyoneCanPay method.toUInt32 then 340 else 572)

/-- Only the isolated path reads the saved selected-index offset. -/
def Offset (method : UInt8) (i : Nat) (m : Memory) : Prop :=
  anyoneCanPay method.toUInt32 → readLE m (hashFrame + 72) 8 = word (104 * i)

/-- Both pointer calculations pass the original txid to the measured
writer. The isolated path retains its source offset in x25. -/
theorem txid
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (slots : Slots body method m)
    (header : HeaderAt m body) (indirect : Offset method i m) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 312, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = idReturn method ∧
      t.regs 10 = context ∧ t.regs 11 = row (inputSource i j method.toUInt32) ∧ t.regs 12 = 32 ∧
      t.regs 23 = row (inputSource i j method.toUInt32) ∧
      (anyoneCanPay method.toUInt32 → t.regs 25 = word (104 * i)) ∧
      InputRegs q i j t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  rv_window mapped ex
  rw [top, tx]
  refine ⟨access (by decide), transactionRead (by decide), ?_⟩
  rw [slots.2.1, header.inputStart]
  by_cases one : anyoneCanPay method.toUInt32
  · have nz := (countMask method).mpr one
    rw [ite_eq_right (by simpa using nz)]
    rv_window mapped ex
    rw [top]
    refine ⟨access (by decide), ?_⟩
    rw [indirect one]
    simp only [idReturn, inputSource, one, ↓reduceIte]
    exact ⟨_, .refl, rfl, rfl, ctx, rfl, rfl, rfl, fun _ => rfl,
      ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩
  have zero := of_not_not (mt (countMask method).mp one)
  rw [zero, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [offset]
  simp only [idReturn, inputSource, one]
  exact ⟨_, .refl, rfl, rfl, ctx, rfl, rfl, rfl, fun h => Bool.noConfusion h,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
