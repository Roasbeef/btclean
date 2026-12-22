import BtcLean.Impl.ISA.RV64.VerifyKeyHashBadKey

/-!
  # Publishing the checker result in EvalChecksig

  The checker returns the signature decision in a0. The caller writes
  it into EvalScript's Boolean first. With NULLFAIL clear the helper
  succeeds for both values of that decision.

  Checked claims:
  * The byte at the supplied destination receives the checked decision.
  * Both branches reach cleanup with a successful operation status.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open Verify (child)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

/-- The Boolean byte written by EvalChecksig into the EvalScript frame. -/
def decisionMemory (m : Memory) (result : Bool) : Memory :=
  storeLE 1 m (child sp + 202) (if result then 1 else 0)

/-- The checker writes the Boolean and succeeds for either reply with NULLFAIL clear. -/
theorem publishResultWith {bits : Word} (result : Bool)
    (clear : bits >>> 14 &&& 1 = 0)
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q bits) (one : q 24 = 1)
    (value : q 10 = if result then 1 else 0) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 530, q, m⟩ (fun t =>
      t.pc = coreRV64EvalCheckSigBase + 432 ∧ t.regs 8 = 1 ∧ t.regs 2 = checkFrame ∧
      t.regs 20 = 0x6028 ∧ t.regs 3 = q 3 ∧ t.regs 4 = q 4 ∧
      t.mem = decisionMemory m result) := by
  obtain ⟨top, _, flags, _, _, guard, _, dst, _⟩ := live
  rv_window mapped ex
  rv_stores mapped ex as written with [dst, value]
  rw [value]
  cases result
  · rw [ite_eq_right (by decide)]
    rv_window written ex
    rw [flags, clear, ite_eq_left (by decide)]
    exact ⟨_, .refl, rfl, one, top, guard, rfl, rfl, rfl⟩
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, top, guard, rfl, rfl, rfl⟩

/-- A false signature and a true signature both complete CHECKSIG
when NULLFAIL is clear. The stored byte distinguishes their results. -/
theorem publishResult (result : Bool)
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q) (one : q 24 = 1)
    (value : q 10 = if result then 1 else 0) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 530, q, m⟩ (fun t =>
      t.pc = coreRV64EvalCheckSigBase + 432 ∧ t.regs 8 = 1 ∧ t.regs 2 = checkFrame ∧
      t.regs 20 = 0x6028 ∧ t.regs 3 = q 3 ∧ t.regs 4 = q 4 ∧
      t.mem = decisionMemory m result) := by
  exact publishResultWith result (by decide) mapped ex live one value

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
