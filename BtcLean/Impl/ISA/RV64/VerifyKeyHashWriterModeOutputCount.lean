import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputCount
import BtcLean.Impl.ISA.Core.LegacyOutputProgress

/-!
  # RV64 output count under the measured signing mode

  NONE sends zero and resumes at the lock time. SINGLE uses
  the selected index plus one. The other modes use the distance
  between the two output pointers and the loaded inverse of five.

  Checked claims:
  * Both tests use the low five bits of the original method.
  * Every count call uses the correct link and unsigned argument.
  * A return to the output loop carries its count in register 18.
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
open Core.Legacy (inputCount)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : hash.length = 20}

open private lowOutputCount unchanged from BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterOutputCount

/-- The masked method selects NONE and SINGLE at exactly the two
constants compared by the output code. -/
theorem outputTests (method : UInt8) :
    (word method.toNat &&& 31 = 2 ↔ isNone method.toUInt32) ∧
    (word method.toNat &&& 31 = 3 ↔ isSingle method.toUInt32) := by
  have wide : word method.toNat = method.toBitVec.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [word, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rfl
  rw [wide]
  simp only [isNone, isSingle, Script.Sighash.baseType, beq_iff_eq, ← UInt32.toBitVec_inj,
    UInt32.toBitVec_and, UInt8.toBitVec_toUInt32]
  bv_decide

/-- The NONE call returns to the lock time. Other calls return
to the output-count test. -/
def outputLink (method : UInt8) : Word :=
  coreRV64SignatureHashBase + (if isNone method.toUInt32 then 710 else 1126)

/-- The linked count call passes the effective count, retaining
that count in the output-loop register whenever there is a loop. -/
theorem callOutputs
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) (ctx : r 20 = context) (tx : r 21 = transaction)
    (index : r 27 = word i) (valid : i < body.inputs.val.length)
    (mode : readLE m (hashFrame + 8) 8 = word method.toNat &&& 31)
    (view : HeaderAt m body) (limits : Spend.TxLimits body)
    (inverse : readLE m coreRV64InverseFiveBase 8 = 0xcccccccccccccccd) :
    let n := outputCount body i method.toUInt32
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 690, r, m⟩ (fun t =>
      t.pc = coreRV64WriteCompactSizeBase ∧ t.regs 1 = outputLink method ∧
      t.regs 10 = context ∧ t.regs 11 = word n ∧ (¬isNone method.toUInt32 → t.regs 18 = word n) ∧
      (∀ j, j ∉ [0, 1, 10, 11, 14, 15, 18] → t.regs j = r j) ∧ t.mem = m) := by
  intro n
  unfold n outputCount outputLink
  obtain ⟨test, last⟩ := outputTests method
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  by_cases empty : isNone method.toUInt32
  · rw [mode, (test.mpr empty), ite_eq_right (by decide), ite_eq_left empty, ite_eq_left empty]
    rv_window mapped ex
    refine ⟨_, .refl, rfl, rfl, ctx, rfl, fun no => (no empty).elim, ?_, rfl⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [unchanged]
  rw [mode, ite_eq_left (by simpa using mt test.mp empty), ite_eq_right empty, ite_eq_right empty]
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  by_cases single : isSingle method.toUInt32
  · rw [mode, last.mpr single, ite_eq_left (by decide), ite_eq_left single]
    rv_window mapped ex
    rv_window mapped ex
    have bound := valid.trans_le limits.inputs
    rw [ctx, index, show word i + 1 = word (i + 1) from (BitVec.ofNat_add i 1).symm,
      Tokenizer.extend_small (by omega), lowOutputCount (by omega)]
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_, rfl⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [unchanged]
  rw [mode, ite_eq_right (by simpa using mt last.mp single), ite_eq_right single]
  change readLE m (coreRV64SignatureHashBase + (2765898#64 + -388)) 8 = _ at inverse
  rv_window mapped ex
  rw [tx, ctx]
  refine ⟨transactionRead (by decide), transactionRead (by decide), access (by decide), ?_⟩
  rw [inverse, hashOutputCount view limits, Tokenizer.extend_small
    (by have := limits.outputs; omega), lowOutputCount limits.outputs]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
