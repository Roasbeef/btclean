import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeSelected
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSkipPath

/-!
  # Deciding which RV64 sequences become zero

  The empty unlocking script reaches a comparison of mode minus
  two with one. Only NONE and SINGLE fall in this unsigned interval.

  Checked claims:
  * The actual word comparison selects exactly the two clearing modes.
  * The other branch stores the original row offset for the sequence load.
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

/-- Only NONE and SINGLE replace nonselected sequences with zero. -/
def clears (method : UInt8) : Bool := isNone method.toUInt32 || isSingle method.toUInt32

/-- The unsigned test on the word subtraction is equivalent to the
independent sequence rule for each possible method byte. -/
theorem clears_iff (method : UInt8) : comparison method ≤ 1 ↔ clears method := by
  have wide : word method.toNat = method.toBitVec.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [word, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rfl
  rw [comparison, wide]
  simp only [clears, isNone, isSingle, Script.Sighash.baseType, Bool.or_eq_true,
    beq_iff_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and, UInt8.toBitVec_toUInt32]
  bv_decide

/-- NONE and SINGLE branch to the zero store. The other path
saves the current row offset before loading its original sequence. -/
theorem skipBack
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (slots : Slots body method m)
    (zero : readLE m (hashFrame + 532) 4 = 0) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 618, r, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + (if clears method then 870 else 656) ∧
      InputRegs q i j t.regs ∧
      t.mem = if clears method then m else store64 m hashFrame (word (104 * j))) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [zero, ite_eq_left (by decide)]
  rv_window mapped ex
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [slots.2.2.2.2.1]
  by_cases clear : clears method
  · have le := (clears_iff method).mpr clear
    rw [ite_eq_left (by simpa [BitVec.le_def] using le), ite_eq_left clear, ite_eq_left clear]
    exact ⟨_, .refl, rfl,
      ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩
  have gt := mt (clears_iff method).mp clear
  rw [ite_eq_right (by simpa [BitVec.le_def] using gt), ite_eq_right clear, ite_eq_right clear]
  rv_window mapped ex
  rw [top, offset]
  exact ⟨writableAt (by decide), _, .refl, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
