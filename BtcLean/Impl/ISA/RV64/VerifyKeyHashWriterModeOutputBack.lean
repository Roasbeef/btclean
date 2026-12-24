import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputSelect

/-!
  # The effective RV64 comparison after an original row

  The row call has already advanced both cursors. Its return
  uses the effective count, which can be shorter than the body.

  Checked claims:
  * Only equality exits the active loop at the checked comparison.
  * The next row retains the original mode and loop registers.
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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : script.length ≤ 10000}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The comparison after an original row uses the measured
count to repeat or finish at the lock-time writer. -/
theorem Sending.rowBack (h : Sending entry body i method bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (limits : Spend.TxLimits body)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (nonempty : ¬isNone method.toUInt32) (fit : j ≤ outputCount body i method.toUInt32)
    (pc : s.pc = coreRV64SignatureHashBase + 1168) (regs : OutputRegisters j s.regs) :
    CheckedArrives permissions s fun t =>
      OutputAt body i j method t ∧ Sending entry body i method bytes t := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  let n := outputCount body i method.toUInt32
  have count : s.regs 18 = word n := h.count nonempty
  have bound : n ≤ 2 ^ 17 := (Core.Legacy.outputCount_valid regular).trans limits.outputs
  change j ≤ n at fit
  have a : (word j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have b : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  conv => lhs; rw [show s = ⟨coreRV64SignatureHashBase + 1168, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [count, regs.1.1]
  refine ⟨_, .refl, ⟨?_, fun _ => regs⟩, h.base, h.count, h.args, h.mode,
    h.saved, h.writes, h.stream⟩
  by_cases more : j < n
  · have ne : word n ≠ word j := by
      intro same
      rw [same, a] at b
      omega
    rw [ite_eq_right (by simpa using ne), ite_eq_left more]
    rfl
  rw [ite_eq_left (by rw [show j = n by omega]; simp), ite_eq_right more]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
