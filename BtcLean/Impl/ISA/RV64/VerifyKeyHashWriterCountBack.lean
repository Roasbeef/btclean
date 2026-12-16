import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountSite
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactRun

/-!
  # Both RV64 input counts rejoin at the same loop header

  The ANYONECANPAY caller still has to store one. The other
  caller branches on the restored register holding the original
  vector length. A selected input makes that length positive.

  Checked claims:
  * Both count return links reach SignatureHash +274.
  * At that point offset 24 holds the number of signed inputs.
  * No other save or stream byte changes in these final steps.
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

/-- A selected input rules out the zero-vector exit. Both return
paths reach the loop with the canonical effective count in its slot. -/
theorem countBack
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) (limits : Spend.TxLimits body)
    (valid : i < body.inputs.val.length)
    (full : anyoneCanPay method.toUInt32 = false → r 18 = word body.inputs.val.length ∧
      readLE m (hashFrame + 24) 8 = word body.inputs.val.length) :
    CheckedArrives permissions ⟨countLink method, r, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + 274 ∧
      (∀ j, j ∈ [2, 3, 4, 8, 9, 20, 21, 27] → t.regs j = r j) ∧
      Framed m t.mem (hashFrame + 24) 8 ∧
      readLE t.mem (hashFrame + 24) 8 = word (inputCount body method.toUInt32)) := by
  unfold countLink inputCount
  split
  · rv_window mapped ex
    rw [top]
    refine ⟨writableAt (by decide), _, .refl, rfl, ?_, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      simp (disch := omega) only [put_apply, ite_eq_right]
    · exact fun _ _ gap => gap.read_store _ _
    exact Scan.read_eight _ _ _
  rename_i all
  obtain ⟨count, saved⟩ := full (Bool.eq_false_iff.mpr all)
  have ne : word body.inputs.val.length ≠ 0 := by
    intro eq
    have len := limits.inputs
    have repr : (word body.inputs.val.length).toNat = body.inputs.val.length :=
      Nat.mod_eq_of_lt (by omega)
    rw [eq] at repr
    change 0 = body.inputs.val.length at repr
    omega
  rv_window mapped ex
  rw [count, ite_eq_left (by simpa using ne)]
  exact ⟨_, .refl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, saved⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
