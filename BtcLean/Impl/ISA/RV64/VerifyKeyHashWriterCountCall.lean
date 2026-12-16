import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterReach
import BtcLean.Impl.ISA.Core.LegacyCount

/-!
  # The RV64 call that counts the signed inputs

  Bit seven chooses between one input and the entire input vector.
  The longer path reloads both vector endpoints, scales the difference
  and saves the count in the caller before entering WriteCompactSize.

  Checked claims:
  * The live bit selects exactly the independent ANYONECANPAY mode.
  * Both checked calls pass the effective input count and the receiver.
  * The full-vector path spills that count and preserves it in x18.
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
variable {body : TxBody} {method : UInt8} {i n : Nat}

open Script.Sighash (anyoneCanPay)
open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize

/-- The bit test at the count branch is exactly ANYONECANPAY. -/
theorem countMask (method : UInt8) :
    mask method ≠ 0 ↔ anyoneCanPay method.toUInt32 = true := by
  have wide : word method.toNat = method.toBitVec.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [word, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rfl
  rw [mask, wide]
  simp only [anyoneCanPay, bne_iff_ne, Ne, ← UInt32.toBitVec_inj,
    UInt32.toBitVec_and, UInt8.toBitVec_toUInt32]
  bv_decide

private theorem lowCount (bound : n ≤ 2 ^ 15) : word n <<< 32 >>> 32 = word n := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The selected call returns either to the local constant store or
to the nonempty vector test. -/
def countLink (method : UInt8) : Word :=
  coreRV64SignatureHashBase + (if anyoneCanPay method.toUInt32 then 270 else 1272)

/-- The full-vector path saves the count before the call. The
single-input path will do so after the call. -/
def countMem (m : Memory) (body : TxBody) (method : UInt8) : Memory :=
  if anyoneCanPay method.toUInt32 then m
  else store64 m (hashFrame + 24) (word body.inputs.val.length)

private theorem other {j d : Nat} {value : Word} (ne : j ≠ d) :
    put r d value j = r j := by simp [put_apply, ne]

/-- The two paths from the mask test call the loaded CompactSize
writer with the actual effective input count for this transaction. -/
theorem countCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) (ctx : r 20 = context) (tx : r 21 = transaction)
    (flag : r 19 = mask method) (stride : r 18 = 0x4ec4ec4ec4ec4ec5)
    (view : HeaderAt m body) (limits : Spend.TxLimits body) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 254, r, m⟩ (fun t =>
      t.pc = coreRV64WriteCompactSizeBase ∧ t.regs 1 = countLink method ∧
      t.regs 10 = context ∧ t.regs 11 = word (inputCount body method.toUInt32) ∧
      (∀ j, j ∉ [1, 10, 11, 15, 18] → t.regs j = r j) ∧
      (anyoneCanPay method.toUInt32 = false → t.regs 18 = word body.inputs.val.length) ∧
      t.mem = countMem m body method) := by
  rv_window mapped ex
  rw [flag]
  by_cases one : anyoneCanPay method.toUInt32 = true
  · rw [ite_eq_right (by simpa using (countMask method).mpr one)]
    rv_window mapped ex
    rw [ctx, countLink, countMem, inputCount, ite_eq_left one, ite_eq_left one, ite_eq_left one]
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, by simp [one], rfl⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [put_apply, ite_eq_right]
  have zero := not_not.mp (mt (countMask method).mp one)
  rw [ite_eq_left (by simp [zero])]
  rv_window mapped ex
  rw [tx, ctx, stride, top]
  refine ⟨transactionRead (by decide), transactionRead (by decide), ?_⟩
  rw [hashInputCount view limits, Tokenizer.extend_small
    (by have := limits.inputs; omega), lowCount limits.inputs]
  rv_stores mapped ex as saved with [top]
  rw [countLink, countMem, inputCount, ite_eq_right one, ite_eq_right one, ite_eq_right one]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, fun _ => rfl, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [other]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
